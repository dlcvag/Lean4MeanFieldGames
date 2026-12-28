# Fidelity comparison: Cauchy Lipschitz estimates from bounded C1 data

Auditor: codex (OpenAI). Date: 7 December 2026.

## Source reconstruction, written before opening the note, Lean or challenge

I read the author's local LaTeX source at
`literature/books/Tran2021/chapter1-HJ.tex`.
The bibliography identity is Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`tranHamiltonJacobiEquationsTheory2021` (paper registry `Tran2021.toml`).

Theorem 1.36, lines 1788–1821, concerns every finite Euclidean spatial dimension n,
a Hamiltonian H(x,p) independent of time, and initial data u0 on R^n. Its premises are:

1. For every R > 0, H is bounded and uniformly continuous on R^n × B(0,R).
2. Uniform coercivity: for every real threshold A, there is a radius R such that
   H(x,p) exceeds A for every x and every sufficiently large p, uniformly in x.
3. There exists C > 0 such that for all x,y,p,q,
   |H(x,p)-H(y,p)| ≤ C(1+|p|)|x-y| and |H(x,p)-H(x,q)| ≤ C|p-q|.
   This is condition `con:H-Lip`, also stated at lines 815–822.
4. u0 belongs to C1(R^n) and has finite C1 norm: both its values and gradient
   are uniformly bounded (lines 1685–1695 and 1809–1812).

The conclusion is existence of a unique viscosity solution of ut+H(x,Du)=0 for
t > 0, with u(x,0)=u0(x), Lipschitz in both space and time on all t ≥ 0.
There exists one finite positive constant C controlling |ut|+|Du| almost
everywhere, independent of x and t. It may depend on H, its structural bounds,
coercivity, the dimension and initial data, not on the evaluation point.
Definition 1.5 (lines 307–331) supplies the standing bounded/uniformly continuous
class on each finite time strip, with C1 touching tests at positive times and
the initial condition. Its printed Du in the test inequality is the test
gradient, as the preceding derivation states; this is recorded in misprint 1.

The proof, lines 1827–1870, has three steps: the barriers u0(x) ± C0 t,
with C0 bounding |H(x,Du0(x))|; comparison after time translation, giving
|u(x,t+s)-u(x,t)| ≤ C0 s; and coercivity giving a uniform spatial Lipschitz
bound from the time bound. The upper barrier is misprinted with a minus at
line 1836; the correct plus is explicit at lines 1696–1699 and is recorded
as misprint 26. The constants can be chosen before the solution is evaluated,
and the spatial constant is uniform over all time slices.

Theorem 1.34 (lines 1663–1714) provides the existence input by taking the
supremum of continuous subsolutions between these two barriers. Theorem 1.36
adds the structural comparison assumption. Its separate uniqueness argument
only needs the structural assumption and bounded uniformly continuous solutions
on each finite strip; coercivity and smooth initial data serve existence and
regularity, not uniqueness itself. I will check whether the audited note
claims the full existence theorem or explicitly identifies its conditional
estimate and uniqueness components.

## Verdict and scope

Verdict: PASS

The three current statements faithfully establish the explicitly disclosed a priori
regularity and uniqueness part of Theorem 1.36. They do not establish existence,
and the note's Statement, Why it matters and Fidelity all identify that limitation.
This is permitted by plan.md section 7, "Restricted statements and project lemmas"
(22 November 2026); it must not be counted as the full existence theorem.
There is no excess premise or assumed conclusion hidden in a bundle.

## Binder and hypothesis table

Here B, L and U mean `cauchy_barriers_of_comparison`,
`cauchy_lipschitz_of_bounded_C1_data` and `cauchy_unique_of_bounded_uc`.
Rows marked B/L/U cover that named binder in each of those statements; inner
quantifiers and the complete project-defined predicate closure are expanded below.
All typeclass instances are the canonical real Euclidean, product or dual instances;
there is no additional project-defined structure with concealed fields.

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| B/L/U `d : ℕ` | standing | Finite Euclidean spatial dimension. The zero-dimensional endpoint is harmless, as discussed below. |
| B/L/U `C : ℝ` | source | The common structural Lipschitz bound in `con:H-Lip`. |
| B/L/U `hC : 0 ≤ C` | source | Source takes a positive bound; allowing zero changes no admissible Hamiltonian, since the bound can be enlarged. |
| B/L/U `H₀` | source | Autonomous real Hamiltonian; momentum is represented by the Euclidean dual and placed first. |
| B/L/U `hHp` | source | Uniform momentum Lipschitz inequality, with constant C independent of x,p,q. |
| B/L/U `hHx` | source | Spatial inequality with precisely the factor 1+norm(p). |
| B/L/U `p` inside `hHp`, `hHx` | source | Every momentum, identified with a Euclidean vector by Riesz. |
| B/L/U `q` inside `hHp` | source | Every second momentum. |
| B/L/U `x` inside `hHp`, `hHx` | source | Every spatial point. |
| B/L/U `y` inside `hHx` | source | Every second spatial point. |
| B `C₀ : ℝ` | source | Any bound for the initial Hamiltonian values, as at source lines 1694–1699. |
| B/L `u₀` | source | The prescribed initial datum. |
| B/L `hu₀ : ContDiff ℝ 1 u₀` | source | C1 regularity in the data assumption `con:u-0-Perron`. |
| B/L `hu₀_bdd` | source | Bounded values, part of the bounded C1 norm. |
| B/L `hu₀_grad` | source | Bounded derivative, the other part of that norm. |
| B/L existential `K : ℝ` in `hu₀_grad` | source | One bound for the entire derivative field, independent of x. |
| B/L `x` and derivative inequality in `hu₀_grad` | source | The bound holds at every spatial point; continuity makes the essential and pointwise bounds equivalent. |
| B `hH_u₀` | source | The initial Hamiltonian is bounded by the specified barrier slope. |
| B `x` inside `hH_u₀` | source | Uniformity over all initial points. |
| L `hH_bdd` | source | Boundedness on every momentum ball, uniformly over all space. |
| L universal `R : ℝ` in `hH_bdd` | source | Source positive open-ball radii are equivalent to all real closed-ball radii by enlarging the radius; negative radii have empty premise. |
| L existential `M : ℝ` in `hH_bdd` | source | A bound depending on R and H, before p and x are quantified. |
| L `p` in `hH_bdd` | source | Every momentum in the specified ball. |
| L `x` in `hH_bdd` | source | Every spatial point, with the same bound M. |
| L condition `‖p‖ ≤ R` in `hH_bdd` | source | Restriction to the bounded momentum set. |
| L `hH₀_coercive` | source | Uniform coercivity of `con:H-coercive`, in threshold form. |
| L universal `M : ℝ` in coercivity | source | Every real lower threshold. |
| L existential `R : ℝ` in coercivity | source | Radius chosen before p and x, hence uniform in x. A nonnegative radius can always be substituted. |
| L `p` in coercivity | source | Every momentum beyond that radius. |
| L `x` in coercivity | source | Every spatial point. |
| L condition `R ≤ ‖p‖` in coercivity | source | Large-momentum condition; strict and non-strict thresholds are equivalent by enlarging radii and thresholds. |
| B/L `u` | ruled (plan.md section 7, Restricted statements and project lemmas) | An existing solution is supplied; this is the explicitly disclosed a priori part, not the existence assertion. |
| U `u` | source | First solution in the uniqueness assertion. |
| U `v` | source | Second solution in the uniqueness assertion. |
| U `g` | source | Common initial values, as in the Cauchy problem and Corollary 1.24. |
| B/L/U `hu_bdd` | standing | Boundedness on each finite closed time slab, the BUC comparison class. |
| B/L/U `hu_uc` | standing | Uniform continuity on each finite closed slab. |
| B/L/U `hu_sol` | source | Both viscosity inequalities in the positive-time interior. |
| B/L/U `hu_init` | source | Exact prescribed initial values. |
| U `hv_bdd` | standing | Same boundedness requirement for v. |
| U `hv_uc` | standing | Same uniform continuity requirement for v. |
| U `hv_sol` | source | Both viscosity inequalities for v. |
| U `hv_init` | source | v has the same initial values g. |
| Each `T : ℝ` in slab hypotheses | standing | Every finite horizon. |
| Each `0 < T` in slab hypotheses | standing | Positive horizon, as in Definition 1.5 and Theorem 1.23. |
| Each `x` in `hu_init`, `hv_init` | source | Pointwise initial equality everywhere in space. |
| B/U conclusion `t : ℝ` | source | Every future time. |
| B/U conclusion `0 ≤ t` | source | Includes the initial endpoint. |
| B/U conclusion `x` | source | Every spatial point. |
| L conclusion existential `C₀ : ℝ` | source | Uniform temporal Lipschitz bound. |
| L conclusion `0 ≤ C₀` | source | A nonnegative norm bound. |
| L temporal conclusion `t : ℝ` | source | Every base time. |
| L temporal conclusion `0 ≤ t` | source | Base time in the Cauchy half-line. |
| L temporal conclusion `s : ℝ` | source | Every forward time increment. |
| L temporal conclusion `0 ≤ s` | source | Includes zero increment; swapping the two times gives the usual Lipschitz estimate. |
| L temporal conclusion `x` | source | Every spatial point, with a uniform temporal constant. |
| L conclusion existential `L : NNReal` | source | One nonnegative spatial Lipschitz bound. |
| L spatial conclusion `t : ℝ` | source | Every time, after the bound L is chosen. |
| L spatial conclusion `0 ≤ t` | source | Includes the initial slice. |
| L spatial conclusion `x` | source | Every first spatial point. |
| L spatial conclusion `y` | source | Every second spatial point. |
| Predicate closure dimension `d` | typing | Same Euclidean dimension throughout the predicate. |
| Predicate closure time set `I = Ioo 0 T` | source | Interior PDE domain, not the closed slab where bounds are imposed. |
| Predicate closure `H = fun _ x p => H₀ p x` | source | Same autonomous Hamiltonian, with the expected argument order. |
| Predicate closure function argument `u` or `v` | source | The solution being tested. |
| `IsViscositySolution` first conjunct | source | `IsViscositySubsolution` is required. |
| `IsViscositySolution` second conjunct | source | `IsViscositySupersolution` is required. |
| Sub/supersolution universal test `φ` | source | Arbitrary scalar C1 test function. Global/domain test equivalence is justified below. |
| Sub/supersolution `ContDiff ℝ 1 φ` | source | Test functions are C1, so their derivatives are genuine. |
| Sub/supersolution `t₀` | source | Every tested time. |
| Sub/supersolution `t₀ ∈ I` | source | Tested times are strictly interior. |
| Sub/supersolution `x₀` | source | Every tested spatial point. |
| Subsolution `IsLocalMaxOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | source | Touching from above, with equality normalization and strictness removable as explained below. |
| Supersolution `IsLocalMinOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | source | Touching from below, with the same equivalence. |

## Source against note; note against Lean

The title and mathematical Statement say regularity and uniqueness. The Fidelity
section explicitly says that existence is unformalized, and identifies the additional
Perron/semicontinuous work needed. Thus supplying `u` is a permitted disclosed
restriction rather than an unnoticed weakening of Theorem 1.36.
The barrier claim is the source's Step 1; deriving it by comparison instead of
Perron's construction changes the proof, not the claim. The third theorem follows
directly from the source's comparison theorem/Corollary 1.24 and appropriately
needs neither coercivity nor C1 initial data.

The source assumes H is BUC on bounded momentum cylinders. The two structural
inequalities already imply uniform continuity there: for norm(p), norm(q) ≤ R,
the change in H is at most C norm(p-q) + C(1+R) norm(x-y).
Consequently `hH_bdd` supplies exactly the remaining boundedness. The source's
open balls and Lean's closed balls are equivalent because all radii are allowed.
Uniform coercivity is preserved, including its order of quantifiers.

Source Definition 1.5 uses half-open finite slabs, while the comparison theorem
explicitly uses closed finite slabs. On the full half-line there is no restriction:
apply the source's half-open condition with a larger horizon before restricting
to [0,T]. Uniform continuity and boundedness of `g` in the uniqueness theorem
follow by restriction from either solution; they need not be duplicated.

I checked all three declarations at `lean/PDEBase/HamiltonJacobi/CauchyLipschitz.lean`
lines 708, 765 and 797 against `Challenges/PDEBase/HamiltonJacobi/CauchyLipschitzData.lean`.
Their signature text, including quantifier order, is identical. The JSON challenge
configuration names all three targets and the correct solution module. The
current compiled export also has these signatures, and its existing checker
receipt reports PASS for all three, with no unproved target. No new build was run.

The conclusion has one time constant and one spatial constant for the entire
half-line, not a new constant on each slab. `t=0` and `s=0` are included. Equality
in uniqueness is pointwise on all nonnegative times, with no claim at negative
times. Spatial momentum is the continuous real dual of Euclidean space; Riesz
identifies it isometrically with the source's gradient vectors. Product order
(t,x) and the product max norm do not affect this finite-dimensional result.
The d=0 case reduces to an ODE with a single spatial point; the spatial estimate
is identically zero and the same comparison/barrier proof establishes the time estimate.

There is a minor explanatory imprecision in Fidelity item 2: Rademacher gives
the a.e. derivative bound from Lipschitz regularity, not the converse for arbitrary
continuous functions. The Cantor function has derivative zero a.e. without being
Lipschitz. The source itself explicitly asserts Lipschitz regularity before its
"in particular" a.e. bound, and the audited Statement/Lean prove that assertion,
so this imprecision is not used to justify the passing target or a false equivalence.

## Definition checks and junk-value audit

The complete local definition closure is `IsViscositySolution`,
`IsViscositySubsolution` and `IsViscositySupersolution` in
`lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean`. Its other local closure item
`IsViscositySubsolution._proof_1` is a theorem, not an assumed proposition.

* **Body: PASS.** The subsolution tests require
  Dφ(t,x)(1,0) + H0(Dφ(t,x) composed with the spatial inclusion,x) ≤ 0;
  the supersolution inequality is reversed. The solution is their conjunction.
  These are the right time derivative, spatial covector and signs.
* **Carrier/type: PASS.** Actual real functions on finite-dimensional Euclidean
  space-time, with the interior domain Ioo(0,T). BUC and initial data are separately
  present in the theorem, so stripping them out of the PDE predicate loses nothing.
* **Well-definedness/representatives: PASS.** These are pointwise functions, not
  almost-everywhere equivalence classes. Relative extrema use only values on the
  domain; extensions outside it cannot change the PDE predicate. At interior
  points this agrees with ambient extrema. This also follows the 3 December
  entry of `docs/SPEC_CHANGES.md`.
* **Characterization: PASS.** Normalizing a test by a constant supplies equality
  at the contact point. Adding ε times the sum of the squared time and spatial
  distances makes an upper contact strict without changing its first derivative;
  subtracting it handles a lower contact. A local C1 test can be multiplied by
  a smooth cutoff equal to one near the contact point and supported inside the
  open domain, then extended by zero. Hence global C1 tests, non-strict relative
  extrema and the source's C1 strict normalized tests characterize the same PDE.
* **Arbitrary choices: PASS.** These predicates use no `Classical.choose`, supremum,
  quotient representative or default branch. Every `fderiv` here is applied to
  a C1 test, or to the C1 datum u0. No derivative of a nonsmooth solution is evaluated.

There is no integral or division in any target or its predicate closure. The note's
supremum description of C0 is safe: K ≥ 0 follows by evaluating the derivative
bound at x=0, the set contains the zero momentum at x=0, and `hH_bdd K` bounds it
above. The proof actually selects any bound M from `hH_bdd K`; it does not use an
empty or unbounded `sSup`. The note's suggested supremum is an alternative valid
choice, not a literal description of the implementation's chosen witness.
Likewise `hH_u₀` implies C0 ≥ 0 by evaluation at x=0, so the barrier theorem does
not rely on an omitted sign assumption.

## Witness dependencies and independent proof sketch

For barriers, C0 is an input fixed before t,x. For regularity, the written
existentials are after the solution binder, so the signature alone permits
dependence on u as well as H0,u0,C. The note's Statement makes only that existential
assertion. The stronger dependency claim in the docstring/proof discussion is
also justified: choose K bounding Du0, then M bounding H0 on the momentum ball K,
and set C0=M. This choice uses only H0 and u0 and their supplied bounds. Choose
a coercivity radius at threshold C0+1 and enlarge it to a nonnegative L; L depends
only on H0 and C0. Neither bound depends on t,s,x,y, the auxiliary horizon, or
any particular value of the solution. There are no existential witnesses in uniqueness.

Here is an independent proof of the disclosed a priori statement. Bounded C1 data
with bounded derivative are globally Lipschitz. Thus u0(x)±C0t are BUC on each
finite slab and satisfy the classical differential sub/supersolution inequalities.
The comparison principle, on [0,t+1], places the given solution between them.
For s≥0 compare the time translate u(t+s,x) against u(t,x)±C0s: the PDE is
autonomous, and the barrier estimate controls their initial difference. This proves
the time Lipschitz estimate with C0 for all t,s≥0. Time doubling/penalization at
a spatial upper test gives H0(p,x)≤C0 for every spatial supergradient at t>0.
Uniform coercivity bounds all such p by one radius. The Euclidean cone comparison
argument (Tran's Lemma 1.33) then gives a spatial Lipschitz bound for each continuous
slice, with that same radius. Time continuity carries it to t=0. Finally, apply
comparison both ways on [0,t+1] to two solutions with the same initial values.
This proof uses only the listed premises and explains why the omitted existence
claim is a separate mathematical task.

## Vacuity, readability, known traps and mechanical warnings

For every d≥1, H0(p,x)=norm(p), C=1, u0=0 and u=v=0 satisfy all premises,
including uniform coercivity and BUC on every slab. Choose K=C0=L=0 when needed
and a coercivity radius max(M,0). This is a mathematical witness, not a newly
compiled Lean test. More generally a constant initial value also works. Thus
the estimates and the uniqueness theorem are not true through inconsistent data.

Each premise has a standard mathematical reading: C1 bounded data, uniform
Hamiltonian structure, coercivity, finite-slab BUC and an interior viscosity PDE.
The target derives barriers rather than assuming the desired regularity. The
disclosed loss is existence only. None of the known compact-support/density,
L-infinity duality, vector-valued target or weak L1 compactness traps applies:
there are no restricted-volume supports, dual representations of function spaces,
vector-valued solution estimates or weak compactness assertions here.

I verified the export's input hash matches the current tree before invoking the
read-only `mfg.check_coherence(root, False)` implementation of `mfg.py coherence`.
It prints no statement warning for this note, and `coherence.disguised_theorems`
on its complete exported closure returns none. The global check exits 1 only
because `docs/ledger.csv` is out of date; it also reports the generic backlog
of 426 upstream declarations without notes. Neither is a disguised hypothesis
of these statements. The ledger and every other non-comparison file were left
unchanged. No other system's comparison or seeded-test answer was read.

The required read-only `audit-form` validation was run with the exact tool path
specified by the user and reported `the form is right (PASS)`.
