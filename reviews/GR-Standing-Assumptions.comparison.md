# Fidelity comparison: GR-Standing-Assumptions

## Source reconstruction (written before opening the note or Lean)

Source: main checkout's literature/papers/GomesRicciardi2026/final_version.tex,
Problem problem_mfg, Assumptions hp, hp2, hp3, hp4, hprect, and Theorem
thm:mainalt (lines 604–621, 709–721, 742–765, 2339–2351, 2410–2417).
The worktree has no literature directory; the source was read in the parent
Lean4MFG checkout.

Fix a positive dimension N, T>0, and a nonempty open box with a_i<b_i.
The rectangular theorem assumes: continuous nonnegative m0, C1 terminal
cost on the closed domain, continuous nonnegative inflow on the closed time
interval and boundary; jointly continuous H, strictly convex and differentiable
in p; jointly continuous f, strictly increasing for positive m. There exist
q>1, r>1 and positive uniform growth constants with two-sided r growth for H
and (q-1) growth for f, for every spatial point, momentum, time and positive
density. The subsequent normalization makes H and f nonnegative. hp3 gives
uniform positive lower and finite upper bounds for m0 and j. hp2 item6.5
requires theta>0, 0<sigma<=1, theta(N+1)<r sigma and a uniform spatial Holder
bound for every x,y,p. Item7 requires r>N(q-1); hp4 requires
r>Nq/(Nq+q-N). hprect requires invariance under each coordinate momentum
reflection. Smooth-boundary and radial assumptions are replaced by hprect.
Constants are existential and uniform in the displayed variables; they may
depend on the fixed data. No normalization of total initial mass is imposed.

## Scope and citation check

The reconstruction above included the full rectangular theorem's setting. This
note deliberately packages only hp and the box, not hp3, hp4 or the other
separate hypotheses. That separation is explicit and faithful. The key
`gomesTimeDependentFirstOrder2024` in bibliography/mfgv10_nn.bib names this
paper (publication year 2026 despite the key's suffix); the local TeX title,
authors and cited passages agree. No external comparison was read.

## Binder and constructor inventory

The following covers Hypothesis and all the arguments of Hypothesis.mk.
Universal point/index variables and domain-membership premises are identified
in their field's row; there are no other project-defined bundles here.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `N` | standing | Finite positive spatial dimension in the source; positivity is a field of Hypothesis. |
| `a` | source | Lower corner in hprect. |
| `b` | source | Upper corner in hprect. |
| `T` | source | Terminal time. |
| `H` | source | Hamiltonian. |
| `Hp` | typing | Named gradient witness, constrained by H_deriv when Hypothesis holds. |
| `f` | source | Coupling. |
| `m0` | source | Initial density. |
| `j` | source | Inflow. |
| `uT` | source | Terminal cost. |
| `q` | source | Density growth exponent. |
| `r` | source | Momentum growth exponent. |
| `C` | source | Single uniform positive growth constant in hp. |
| `dim_pos` | standing | N>=1 throughout the PDE setting. |
| `time_pos` | source | Problem problem_mfg: T>0. |
| `box_nondeg` | source | hprect item10, every coordinate i. |
| `q_gt` | source | hp: q>1. |
| `r_gt` | source | hp: r>1. |
| `C_pos` | source | hp: C>0. |
| `m0_continuous` | source | hp item1 on the open box. |
| `m0_nonneg` | source | hp item1, every x in the box. |
| `uT_c1` | ruled | Recorded owner decision docs/GR_GU_QUESTIONS.md question 3, 24 November 2026; C1 on the closed box. |
| `j_continuous` | source | hp item1 on closed time interval times boundary. |
| `j_nonneg` | source | hp item1, every lateral point. |
| `H_continuous` | source | hp item2, jointly in x,p. |
| `H_strictConvex` | source | hp item2, every x in the open box; all momenta. |
| `H_deriv` | source | hp item2, every x and p; dotFunctional identifies the Euclidean gradient. |
| `H_growth` | source | hp item2, every x,p, both bounds, same C. |
| `f_continuous` | source | hp item3, jointly in t,x,m, m>0. |
| `f_strictMono` | source | hp item3, every t,x, and both positive scalar arguments. |
| `f_growth` | source | hp item3, every t,x and m>0, exponent q-1. |
| `f_vacuum` | ruled | Recorded owner decision docs/GR_GU_QUESTIONS.md question 3, 24 November 2026: right-continuous value at zero. |

## Comparison and definition verdicts

Body: PASS. All nineteen fields translate the note, with the same open/closed
sets, strict inequalities, quantifier order and uniform constant. Supplying
q,r,C as parameters is the predicate whose existential quantification is hp;
it does not assert that every choice satisfies hp. No positivity normalization
of H or f is spuriously required: hp itself precedes that normalization.

Carrier/type: PASS. Fin N -> R is finite-dimensional Euclidean coordinate
space; vnorm is sqrt(sum p_i^2), not its ambient sup norm. Function values
outside the stated domains are unconstrained extensions, never tested by hp.
Closed-box ContDiffOn is the accepted reading of C1 up to the boundary.

Representative independence: PASS. These are pointwise continuous data, not
Lp equivalence classes. Hp is uniquely determined on the open box by the
Frechet derivative; its off-domain values do not matter.

Characterization: PASS, with the explicitly recorded vacuum convention.
There is no hidden boundedness of m0 or extra continuity of Hp. The right
limit at zero is a deliberate accepted addition, not smuggled in as hp.

Arbitrary choice/junk values: PASS. HasFDerivAt asserts a genuine derivative;
there is no use of fderiv's zero fallback. C>0 protects inversion. Real powers
are evaluated on nonnegative norms or strictly positive densities. There is
no integral, unbounded supremum or Classical.choose in this predicate.

Nonvacuity: the explicit instance in NonVacuity.lean, theorem hypothesis,
uses N=1, box (0,1), T=1, H=p^2, Hp=2p, f=m, m0=j=1, uT=0,
q=r=2, C=1. Its inequalities and derivative can also be verified directly.
I inspected its proof text; I did not run a Lean build in this audit.

Readability and weak targets: this is a readable data predicate, not an
existence theorem disguised as a definition. Hypothesis.mk merely packages
the listed fields. No witness or constant depends on a point where the source
requires uniformity. The four known traps (compact support, Linfinity duality,
vector targets, L1 weak compactness) introduce no issue here; the only vector
space is the specified finite-dimensional coordinate space.

Mechanical check: `PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence`
completed with 1020 notes and 0 problems. No warning names this statement or
a zero-argument Prop in its closure. The two GR warnings concern open tasks
for the existence and uniqueness theorems, not this definition; remaining
warnings concern FGU/GPSM tasks. The 393 missing upstream-note notice is global.

Verdict: PASS
The hp predicate and its constructor match the note and the cited source,
with the expressly recorded interpretation at vacuum and on the closure.
