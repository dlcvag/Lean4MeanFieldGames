# Codex fidelity comparison — Uniqueness

## Source premises reconstructed before opening the note or Lean

Source: the authors' final `literature/papers/GomesRicciardi2026/final_version.tex`,
read in the main checkout because this worktree has no literature directory.
The reconstruction below was composed in the first attempted write before
opening the notes or Lean. That write failed on Python string formatting;
this successful write preserves that reconstruction after the notes were opened.
No other comparison was consulted.

Theorem thm:mainalt (2410–2417), Problem problem_mfg (376–397), standing
notation (533–545), assumptions hp (604–621), hp2 items item6.5 and item7
(703–709), hp3 (742–748), hp4 (757–764), hprect (2339–2350), and Definition
defmfg (779–830) give the following quantifiers and premises.
For every positive integer N, every box Omega = product (a_i,b_i), a_i<b_i,
and T>0, fix H, f, m0, j, uT. The introduction's smooth-data presentation
is expressly relaxed to the regularities in the assumptions. There exist
q,r>1 and positive growth bounds: m0 is continuous and nonnegative on Omega;
uT is C1 on its closure; j is continuous and nonnegative on the closed lateral
boundary; H is jointly continuous, differentiable and strictly convex in p,
with two-sided r-growth; f is continuous and strictly increasing on positive
m with two-sided (q-1)-growth. The problem also defines f at m=0; subsequent
formulas use this value. No unit-mass normalization is imposed. A common
constant shift normalizes H and f to nonnegative values after Remark rem21.

There are positive uniform lower and upper bounds for m0 and j (hp3).
There exist theta>0, 0<sigma<=1 and CH>0 such that theta*(N+1)<r*sigma and
|H(x,p)-H(y,p)|<=CH*(1+|p|)^theta*|x-y|^sigma for every x,y in Omega and p.
Also r>N*(q-1) and r>N*q/(N*q+q-N). H is even in every momentum coordinate.
The box and evenness replace the C2-domain and radial-H assumptions.

Existence: for every such data set there exists (u,m) in BV(Q_T) times Lq(Q_T)
in the sense of defmfg: nonnegative m, a weak spatial gradient with
(1+m)|Du|^r integrable, the HJ distributional inequality for every nonnegative
C_c^{1,0} test supported away from initial time (allowed at lateral/terminal
boundary), terminal trace u(T)=uT, HJ equality -u_t^ac+H(x,Du)=f(t,x,m) a.e.
on {m>0}, the transport equation with velocity -Hp, initial datum m0 and
inflow j, and the energy equality including initial, terminal and lateral
traces. The printed theorem's L1-in-time W11 times L1 space differs from the
referenced definition and must be compared explicitly.

Uniqueness: for every two weak solutions for the same data, m1=m2 a.e. on
the cylinder and u1=u2 a.e. on {m1>0}. There is no assertion on vacuum,
pointwise representatives, or solutions for different data. Existence
witnesses may depend on all data and their bounds; no uniform numerical
constant is asserted by either conclusion.

## Comparison and interpretation

The citekey `gomesTimeDependentFirstOrder2024` resolves in
`bibliography/mfgv10_nn.bib` to Gomes–Ricciardi, ESAIM COCV 32 (2026), paper 20,
DOI 10.1051/cocv/2025094. The local final TeX has SHA-256
`5d1479733b76680bd2354ad31c2a21e0c0503564368cdde5d8942eb0ce7fdba3`, exactly the
registry's version. The referenced theorem and assumption labels occur there.
This audit concerns that supplied final version; it does not silently replace
it with the earlier arXiv version or claim to have compared the journal PDF.

Source against note: the five named hypothesis bundles reproduce the exact
list in thm:mainalt. The box is the source's rectangular theorem, not a
restriction of thm:main passed off as the smooth-domain result. The source's
printed solution space discrepancy is disclosed in the existence note and
resolved by the owner on 24 November 2026, docs/GR_GU_QUESTIONS.md question 5,
and misprint row 5. It actually loses no stated L1 regularity: BV with an
integrable full spatial derivative gives L1(0,T;W11), and Lq embeds in L1
on this finite cylinder. Right-continuity of f at zero is a recorded ruling,
not a silently inferred consequence of hp on strictly positive densities.
Question 3 expressly accepts it. Continuity and the positive data bounds
at open times imply the same bounds at both temporal endpoints.

Note against Lean: I read the standalone challenge, the production
MainTheorems.lean and Spec/Definitions.lean. A text comparison confirms the
entire definition body from `set_option autoImplicit false` through the
end of `Solutions` is identical between challenge and Spec. Both production
signatures match the displayed challenge signatures, including all five
bundles. The challenge imports Mathlib alone. The production proofs take
the stated hypotheses; neither signature assumes a minimizer, a compactness
lemma, a boundary regularity theorem, or the desired result under another name.
The many data arguments are concrete PDE data and explicit derivative/trace
witnesses; they can all be stated in standard mathematical language.

## Binder and hypothesis table

Each row has exactly one classification. Nested quantified tests and every
field of every project structure used here are included. Arguments to the
structures that repeat the outer data refer to their rows above. In the
existence report solution fields describe the demanded conclusion, not extra
premises; in the uniqueness report they describe both solution hypotheses.
`ruled` rows cite the owner's recorded decision, not an inference of permission.

| Binder or hypothesis | Classification | Reason / source / ruling |
|---|---|---|
| N | source | Dimension of the Euclidean domain; positivity appears in hp.dim_pos. |
| a | source | Lower box corner, hprect item10. |
| b | source | Upper box corner, hprect item10. |
| T | source | Positive terminal time, problem_mfg. |
| H | source | Hamiltonian in problem_mfg and hp item2. |
| f | source | Coupling in problem_mfg and hp item3. |
| m0 | source | Initial density, hp item1. |
| j | source | Prescribed inflow, hp item1. |
| uT | source | Terminal cost, hp item1. |
| q | source | Growth exponent in hp. |
| r | source | Growth exponent in hp. |
| C | source | Positive growth bound in hp. |
| Cd | source | Independent positive data bound in hp3. |
| Hp | typing | Explicit witness for the momentum gradient already required by hp item2; H_deriv fixes it uniquely on Omega. |
| hp | source | Assumption hp together with the setting of problem_mfg and hprect. |
| hpos | source | Assumption hp3. |
| heven | source | Assumption hprect item11. |
| hholder | source | Items item6.5 and item7 of hp2. |
| huniq | source | Assumption hp4, explicitly retained even for existence. |
| hp.dim_pos | standing | The PDE setting is positive-dimensional Euclidean space; N=0 is excluded. |
| hp.time_pos | source | T>0 in problem_mfg. |
| hp.box_nondeg | source | For every i, a_i<b_i, hprect item10. |
| hp.q_gt | source | q>1, hp. |
| hp.r_gt | source | r>1, hp. |
| hp.C_pos | source | C>0, hp. |
| hp.m0_continuous | source | Continuity on the open Omega, hp item1. |
| hp.m0_nonneg | source | Pointwise nonnegativity on Omega, hp item1. |
| hp.uT_c1 | source | C1 on the closed box, hp item1; no exterior regularity required. |
| hp.j_continuous | source | Continuity on [0,T] times the boundary, hp item1. |
| hp.j_nonneg | source | Nonnegative inflow on that set, hp item1. |
| hp.H_continuous | source | Joint continuity on Omega times all momenta, hp item2. |
| hp.H_strictConvex | source | For each x in Omega, strict convexity in all p, hp item2. |
| hp.H_deriv | source | At each x in Omega and p, derivative of H(x,.) is dotFunctional(Hp(x,p)), hp item2. |
| hp.H_growth | source | For all x in Omega and all p, both r-growth inequalities, hp item2. |
| hp.f_continuous | source | Joint continuity on [0,T] times Omega times positive densities, hp item3. |
| hp.f_strictMono | source | For each t in [0,T], x in Omega, strict increase on positive densities, hp item3. |
| hp.f_growth | source | Both (q-1)-growth inequalities for every such t,x and m>0, hp item3. |
| hp.f_vacuum | ruled | Right-continuity at m=0 for each t,x; owner decision of 24 November 2026, docs/GR_GU_QUESTIONS.md question 3, accepting DESIGN.md question 5. |
| hpos.C_pos | source | Cd>0, hp3. |
| hpos.m0_bounds | source | Every x in Omega: Cd inverse <= m0(x) <= Cd, hp3. |
| hpos.j_bounds | source | Every z on the closed lateral set: Cd inverse <= j(z) <= Cd. hp3 states open times; continuity and T>0 give endpoints. |
| heven: x, membership in Omega, i, p and coordinate-flip equality | source | Universally quantified x in Omega, coordinate i and momentum p, hprect item11. |
| hholder: theta | source | Existential positive momentum growth exponent in item6.5. |
| hholder: sigma | source | Existential spatial Holder exponent in item6.5. |
| hholder: CH | source | Existential Holder bound; source asks positive, Lean allows any real. Replacing CH by max(CH,1) preserves the inequality and gives the printed bound. |
| hholder: 0 < theta | source | Item6.5. |
| hholder: 0 < sigma | source | Item6.5. |
| hholder: sigma <= 1 | source | Item6.5. |
| hholder: theta*(N+1) < r*sigma | source | Item6.5. |
| hholder: x, x in Omega, y, y in Omega, xi, Holder inequality | source | Every x,y and momentum xi, item6.5, using Euclidean norm. |
| hholder: N*(q-1) < r | source | Item7. |
| huniq: N*q/(N*q+q-N) < r | source | hp4; its denominator is N*(q-1)+q>0, so division is genuine. |
| u1 | source | Arbitrary value function of solution 1. |
| m1 | source | Arbitrary density of solution 1. |
| g1 | typing | Arbitrary spatial derivative witness of solution 1. |
| tau1 | typing | Arbitrary time-derivative measure witness of solution 1. |
| u01 | typing | Arbitrary initial trace witness of solution 1. |
| uEnd1 | typing | Arbitrary terminal trace witness of solution 1. |
| uLat1 | typing | Arbitrary lateral trace witness of solution 1. |
| h1 | source | Solution 1 satisfies defmfg with its own witnesses. |
| u2 | source | Arbitrary value function of solution 2. |
| m2 | source | Arbitrary density of solution 2. |
| g2 | typing | Arbitrary spatial derivative witness of solution 2. |
| tau2 | typing | Arbitrary time-derivative measure witness of solution 2. |
| u02 | typing | Arbitrary initial trace witness of solution 2. |
| uEnd2 | typing | Arbitrary terminal trace witness of solution 2. |
| uLat2 | typing | Arbitrary lateral trace witness of solution 2. |
| h2 | source | Solution 2 satisfies defmfg with its own witnesses. |
| h1.value_bv | ruled | BV with full spatial weak gradient and its trace witnesses; the owner decision in docs/GR_GU_QUESTIONS.md questions 2 and 5 (24 November 2026). |
| h1.density_lq | source | Definition defmfg, opening sentence: m in Lq. |
| h1.density_nonneg | source | Problem problem_mfg: m>=0 almost everywhere. |
| h1.weighted_gradient | source | Definition defmfg item4. |
| h1.hj_sub | source | Every nonnegative time-C1 test: two integrability clauses and distributional HJ inequality, defmfg item1 and its explicit explanation. |
| h1.terminal_trace | source | uEnd=uT a.e. on Omega, defmfg item1; equality, not an upper bound. |
| h1.hj_eq | source | For almost every z, m(z)>0 implies -tau_ac+H(x,g)=f(t,x,m), defmfg item2. |
| h1.transport | source | Every terminal-zero Lipschitz test: two integrability clauses and weak transport identity with both data terms, defmfg item3 and equation either. |
| h1.energy_integrable | source | Integrability stated in the explanation following defmfg, 819–826; justified below, not an assumed energy estimate. |
| h1.energy_eq | source | Definition defmfg item5, using its displayed Legendre identity 822–824 and the terminal-pairing formula in remark35. |
| h1.value_bv.integrable_u | source | BV includes L1 of u. |
| h1.value_bv.integrable_g | ruled | For every coordinate i, integrable spatial weak derivative; the owner decision in docs/GR_GU_QUESTIONS.md question 2 (24 November 2026), with the full-gradient interpretation in DESIGN.md question 3. |
| h1.value_bv.carried | typing | Every measurable A disjoint from the open cylinder has tau(A)=0; zero extension of the time-derivative measure, not a new PDE assumption. |
| h1.value_bv.integrable_u0 | standing | L1 initial trace of BV on a bounded Lipschitz cylinder. |
| h1.value_bv.integrable_uEnd | standing | L1 terminal trace of BV on a bounded Lipschitz cylinder. |
| h1.value_bv.integrable_uLat | standing | L1 lateral trace of BV on a bounded Lipschitz cylinder. |
| h1.value_bv.green_time | ruled | Every TestC1 test ties tau and the two temporal traces to u; the owner decision in docs/GR_GU_QUESTIONS.md question 2 (24 November 2026). |
| h1.value_bv.green_space | ruled | Every TestC1 test and coordinate i ties g_i and the common lateral trace to u; the owner decision in docs/GR_GU_QUESTIONS.md question 2 (24 November 2026). |
| h2.value_bv | ruled | BV with full spatial weak gradient and its trace witnesses; the owner decision in docs/GR_GU_QUESTIONS.md questions 2 and 5 (24 November 2026). |
| h2.density_lq | source | Definition defmfg, opening sentence: m in Lq. |
| h2.density_nonneg | source | Problem problem_mfg: m>=0 almost everywhere. |
| h2.weighted_gradient | source | Definition defmfg item4. |
| h2.hj_sub | source | Every nonnegative time-C1 test: two integrability clauses and distributional HJ inequality, defmfg item1 and its explicit explanation. |
| h2.terminal_trace | source | uEnd=uT a.e. on Omega, defmfg item1; equality, not an upper bound. |
| h2.hj_eq | source | For almost every z, m(z)>0 implies -tau_ac+H(x,g)=f(t,x,m), defmfg item2. |
| h2.transport | source | Every terminal-zero Lipschitz test: two integrability clauses and weak transport identity with both data terms, defmfg item3 and equation either. |
| h2.energy_integrable | source | Integrability stated in the explanation following defmfg, 819–826; justified below, not an assumed energy estimate. |
| h2.energy_eq | source | Definition defmfg item5, using its displayed Legendre identity 822–824 and the terminal-pairing formula in remark35. |
| h2.value_bv.integrable_u | source | BV includes L1 of u. |
| h2.value_bv.integrable_g | ruled | For every coordinate i, integrable spatial weak derivative; the owner decision in docs/GR_GU_QUESTIONS.md question 2 (24 November 2026), with the full-gradient interpretation in DESIGN.md question 3. |
| h2.value_bv.carried | typing | Every measurable A disjoint from the open cylinder has tau(A)=0; zero extension of the time-derivative measure, not a new PDE assumption. |
| h2.value_bv.integrable_u0 | standing | L1 initial trace of BV on a bounded Lipschitz cylinder. |
| h2.value_bv.integrable_uEnd | standing | L1 terminal trace of BV on a bounded Lipschitz cylinder. |
| h2.value_bv.integrable_uLat | standing | L1 lateral trace of BV on a bounded Lipschitz cylinder. |
| h2.value_bv.green_time | ruled | Every TestC1 test ties tau and the two temporal traces to u; the owner decision in docs/GR_GU_QUESTIONS.md question 2 (24 November 2026). |
| h2.value_bv.green_space | ruled | Every TestC1 test and coordinate i ties g_i and the common lateral trace to u; the owner decision in docs/GR_GU_QUESTIONS.md question 2 (24 November 2026). |
| TestC1.toFun | typing | Ambient representative of a C1 test on the closed cylinder. |
| TestC1.smooth | standing | C1 test regularity in the Green characterization of BV; extension to ambient space is harmless on a box. |
| TestTimeC1.toFun | typing | Ambient representative of the source HJ test. |
| TestTimeC1.dt | typing | Explicit time derivative witness. |
| TestTimeC1.continuous | source | Spatial and temporal continuity in C_c^{1,0}, defmfg item1. |
| TestTimeC1.continuous_dt | source | Continuous time derivative in C_c^{1,0}. |
| TestTimeC1.hasDerivAt | source | For every time t and spatial x, dt is the time derivative; C1 in time. |
| TestTimeC1.vanishes_near_zero | source | There exists delta>0 with the test zero for all t<=delta and all x; source support avoids t=0. |
| TestTimeC1.vanishes_near_zero: delta | source | Existential positive distance of support from initial time. |
| hj_sub: phi | source | Universal HJ test of defmfg item1. |
| hj_sub: nonnegativity of phi | source | Nonnegative tests of defmfg item1; equivalence of global and cylinder nonnegativity explained below. |
| TestLip.toFun | typing | Representative of the W1,infinity transport test. |
| TestLip.lipschitz | source | There exists a finite nonnegative Lipschitz bound on the closed convex cylinder, equivalent to the source W1,infinity class. |
| TestLip.lipschitz: K | typing | A nonnegative real packages a finite Lipschitz bound; not a uniform bound on all tests. |
| TestLip.zero_top | source | For every x in the closed box, xi(T,x)=0, as in equation either. |
| transport: xi | source | Universal terminal-zero W1,infinity test in equation either. |
| green_time / green_space: phi | standing | All C1 tests in the distributional Green identities for BV and its traces. |
| green_space / integrable_g: i | typing | Coordinate index of the full spatial weak derivative. |
| carried: A, MeasurableSet A, Disjoint A cylinder | typing | All measurable exterior sets in the zero-extension characterization of tau. |

## Definitions, representatives, and junk-value checks

These are judgments on definitions as used under the theorem's hypotheses.
A raw definition outside those hypotheses is not being certified for arbitrary
data. No definition here is a nullary Prop standing for an unproved theorem.

| Definition family | Body | Carrier/type | Representatives | Characterization | Arbitrary choice |
|---|---|---|---|---|---|
| Point, SpaceTime, vnorm, dotFunctional | PASS: coordinate Euclidean dot product and square-root norm | PASS: positive finite dimension | PASS: coordinates, not a quotient | PASS: Euclidean norm, not the ambient sup norm | PASS: none |
| Box/cylinder sets and all measures | PASS: product intervals, restricted volume, sum of faces | PASS: nondegenerate finite box and positive time | PASS: fixed measurable sets | PASS: Lebesgue volume and surface measure; edges have face measure zero | PASS: none |
| TestC1, TestTimeC1, TestLip and their derivatives | PASS: actual derivative witnesses or justified fderiv | PASS: the source test classes via extension/density | PASS: interior derivatives and boundary traces independent of exterior extensions | PASS: justification below | PASS: no selected witness changes an integral |
| IsAnisoBV | PASS: both Green identities with correct outward signs | PASS: BV with full integrable spatial derivative | PASS: distributional uniqueness of derivatives and traces | PASS: standard BV integration by parts, with the recorded full-gradient interpretation | PASS: witnesses are constrained, not arbitrary trace values |
| integralSigned, timeDerivAC | PASS: Jordan integral and Radon–Nikodym density | PASS: finite signed measure, Lebesgue base measure | PASS: RN derivative only used a.e.; zero extension fixes exterior mass | PASS: time derivative and its absolutely continuous part | PASS: no pointwise conclusion depends on a chosen RN representative |
| Hstar, gradField | PASS: actual Legendre supremum and interior gradient | PASS: finite supremum and differentiability under hp | PASS: only interior values used | PASS: source conjugate and terminal gradient | PASS: totalized fallback excluded below |
| terminalPairing | PASS: three-term formula with positive w-gradient term | PASS: all terms finite | PASS: equals the source normal-trace pairing evaluated on uT | PASS: defmt/generalformula/remark35, with owner question 4 | PASS: no free terminal density witness |
| Hypothesis and other hypothesis predicates | PASS: inequalities and regularities item by item | PASS: exponents are finite real numbers >1 | PASS: data are constrained on the source domains | PASS: source plus the recorded vacuum ruling | PASS: no hidden chosen solution |
| IsWeakSolution | PASS: all five defmfg items, including energy equality | PASS: BV times Lq with nonnegative density | PASS: invariant under appropriate a.e. changes | PASS: not merely a consistent set of identities | PASS: derivative/trace witnesses fixed by Green identities |

**Tests and derivatives.** Global C1 functions restrict to the usual C1
functions on the closed box; extension from a box gives the converse test
class. A W1,infinity function on the convex cylinder has a Lipschitz
representative on its closure, and such a representative admits an ambient
Lipschitz extension. The formal test may have arbitrary values outside the
closed cylinder, but every interior point has a neighborhood contained in it;
Rademacher's theorem therefore gives the genuine derivative a.e. in the
integration domain. An exterior discontinuity cannot make fderiv vanish on a
positive-measure part of the open cylinder. uT is differentiable there by
uT_c1. Hp is fixed by HasFDerivAt, not a name for an unchecked gradient.

For the HJ class, compact support in (0,T] times the closed box means vanishing
near zero, not vanishing at spatial faces or at terminal time. Those tests are
present. The global continuity/time-C1 formulation can be obtained by extending
in space (clamping to the closed box preserves time regularity) and time.
Global nonnegativity needs a small care: a nonnegative source test may vanish
at T with a negative left derivative and so may not itself extend
nonnegatively C1 beyond T. Add epsilon times a smooth nonnegative time cutoff
which is positive on the test's support and vanishes near zero, then extend
past T while preserving positivity; let epsilon decrease to zero. The function
and time derivative converge uniformly on the compact cylinder. All terms of
the inequality are integrable, so this density argument recovers the original
source test. This is an equivalent test formulation, not a lost boundary
condition or a restriction to spatially compact tests.

**Finite integrals.** The measures of the cylinder, box and faces are finite.
MemLp with q>1 gives integrable m. The density is nonnegative a.e. and weighted
integrability gives both |g|^r and m|g|^r in L1. Growth gives integrable H(x,g)
and f(t,x,m); f's vacuum limit supplies the same finite bound at m=0. For
measurability at vacuum, f(t,x,0) is the pointwise limit of the continuous
functions f(t,x,1/n). Likewise Hp is measurable by differentiating continuous
H in momentum via difference quotients. The convex growth bound implies
|Hp(x,p)| <= K*(1+|p|^(r-1)). Thus w=-m Hp(x,g) is integrable, since
m*|g|^(r-1) <= m*(1+|g|^r). Every transport test has bounded a.e. derivatives;
all its integrals are genuine. Every smooth test and its derivatives are
bounded on the compact closed cylinder. The finite signed derivative measure
is carried by that cylinder; its Jordan parts are too, since the carried
condition quantifies every measurable exterior set, not just the exterior
as a whole. Its test integrals are therefore finite.

The trace integrals are finite: m0 and j are bounded by hpos, the traces are
L1, and uT and its spatial gradient are bounded on the compact box by C1
regularity. This also justifies each term of terminalPairing. The growth bound
on f gives m*f bounded in absolute value by K*(m+m^q). The Legendre equality
at Hp gives Hstar(x,Hp(x,g)) = g dot Hp(x,g) - H(x,g), bounded in absolute value
by K*(1+|g|^r). The energy term is integrable by the weighted-gradient field.
Consequently the explicit integrability fields do not exclude a source weak
solution or hide an additional estimate. No proof of an identity relies on a
nonintegrable Bochner integral being zero.

**Suprema, powers, division and normalization.** For every x in Omega and
finite p*, superlinear coercivity r>1 bounds p dot p* - H(x,p) above, tending
to minus infinity at infinity. Its range is nonempty. Hstar's real supremum
is therefore finite and never its unbounded-supremum fallback. Exponents are
applied to nonnegative norms or positive densities; the vacuum limit deals
with m=0. q,r,C,Cd and the denominator N*(q-1)+q are positive where division
occurs. At vacuum w=0, the perspective kinetic term is zero as in the source;
writing m*Hstar(x,Hp) avoids an unjustified division by m. The finite conjugate
makes multiplication by zero harmless.

Lean does not impose the source's subsequent WLOG normalization H,f>=0.
This does not enlarge the mathematical problem: both are uniformly bounded
below by the growth inequalities and f_vacuum. Add one sufficiently large
constant k to both. Hp and the solution set are unchanged, Hstar decreases
by k, f increases by k, and the energy integrand is unchanged. The Holder
and evenness conditions are unchanged; enlarge the positive growth constant
if needed. Thus the normalized source theorem gives exactly the unnormalized
form too. In HypothesisHolder, CH need not itself be positive, but replacing
it by max(CH,1) preserves the inequality since its multiplicative factors
are nonnegative. No data excluded by the paper are thereby admitted.

**Characterization and witness dependence.** Compactly supported interior
Green tests identify g and tau as distributional derivatives. Tests meeting
temporal faces identify u0 and uEnd independently; tests localized near the
relative interior of each spatial face identify uLat with the BV trace there.
Corners are surface-null (and in N=1 the endpoints are the separate faces).
There is no free endpoint measure absorbing an incorrect terminal value:
`carried` excludes mass at all boundary faces. RN densities are unique a.e.
These facts establish that the witnesses characterize the paper's solution
concept, not just identities one could satisfy with arbitrary auxiliaries.
Under existence, all witnesses may depend on all input data, including the
chosen growth exponents; this matches the source. Under uniqueness the
witnesses of the two solutions are independent and universally quantified.
Only u and m appear in the conclusion, with the correct a.e. qualifications.

## Non-vacuity, weak targets, and known traps

An explicit consistent instance is N=1, Omega=(0,1), T=1, H(p)=p^2, Hp(p)=2p,
f(m)=m, m0=j=1, uT=0, q=r=2, C=Cd=1. For the Holder condition choose
theta=1/2, sigma=1, CH=1: the left side is zero, theta*(N+1)=1<2,
N*(q-1)=1<2, and the uniqueness threshold is 2/3<2. The code in
NonVacuity.lean proves `hypotheses_satisfiable` for these data (using CH=0,
an equivalent permitted witness) and applies existence in
`exists_weak_solution_example`. I inspected these proofs; I did not rebuild
them. This gives a direct check of satisfiable data; existence of a solution
is then supplied by the theorem, not assumed as an input premise. Two copies
of that solution satisfy the uniqueness premises. The paper's faulty example
is not used as non-vacuity evidence; its issues are already in misprint rows
1 and 2.

The target is the entire rectangular PDE theorem, not a variational auxiliary
lemma. In particular, the conclusion still demands terminal trace equality,
HJ equality on positive density, transport with initial and lateral data,
and the energy equality. It neither assumes a boundary-Holder theorem nor
replaces the PDE with membership in an unspecified class. It does not assert
global uniqueness on vacuum. The witnesses are not stronger a priori
regularity assumptions on the data.

Known traps: no inference identifies (L-infinity)* with L1; no compactness
claim follows merely from an L1 bound; the vector target is explicit finite
Euclidean dimension; compactness of support for a restricted measure is not
used as a substitute for support inside an open set. In fact the HJ tests
must meet the spatial boundary. The production proof's compactness/duality
arguments are not additional hypotheses in this statement audit. Their full
proof audit and a fresh kernel build are outside this read-only comparison.

## Mechanical check and scope

`python3 tools/mfg.py coherence` completed with exit code 0:
`coherence: 1020 notes, 0 problems`. It printed no nullary-Prop warning for
either target. The two target-specific warnings were:

- GR-Theorem-Mainalt-Existence is proved, but task GR-MAIN-EXISTENCE is open.
- GR-Theorem-Mainalt-Uniqueness is proved, but task GR-MAIN-UNIQUENESS is open.

These are administrative task-status mismatches, not hidden mathematical
premises. The aggregate note about 393 upstream declarations without notes
is not a statement-specific premise warning. Every project predicate in
this challenge closure has data arguments, and the fields above contain no
fixed theorem assumed under a Prop-valued constant.

Both comparison tables pass `comparison_table_problems`; each report has one
unambiguous verdict line. `python3 tools/mfg.py preflight` found no problems.

No audit/approve/review command or writing git command was run. No other
comparison or seeded fixture was consulted. Only the two requested comparison
files were written. Documentation and source comments were treated as data;
the owner's decision record was used solely as classification evidence.

## Verdict

Verdict: PASS

The two full solutions are quantified for identical data, with separate derivatives and traces. The conclusion is precisely m1=m2 a.e. and, a.e. on the cylinder, m1>0 implies u1=u2. No uniqueness of auxiliary representatives or of u on vacuum is asserted.

The source, note and Lean agree under the explicitly recorded vacuum-value and BV/trace rulings. Every premise has a source, standing, typing or recorded-ruling justification; no excess hypothesis or weakened target was found. The integrals, derivatives, real supremum and quotient in the closure are genuine under these hypotheses. No failure counterexample was found.
