# Fidelity comparison: Lax-Oleinik-Semigroup-Properties

Source reconstruction, written before opening the note, Lean or challenge.

Tran, literature/books/Tran2021/chapter-weakkam.tex:17–30,148–191:
fix n and a C² Hamiltonian on T^n × R^n with θ I ≤ D²pp H ≤ θ⁻¹ I
for some θ>0, at all positions and momenta. Its Legendre Lagrangian is C²
and satisfies corresponding two-sided positive velocity Hessian bounds.
For every continuous periodic v, every x and t≥0, T_t v(x) is the infimum
over absolutely continuous curves ending at x of integral L plus v at time 0.
The five claims quantify over all s,t≥0 (composition), all continuous v,w
with v≤w (order), every real c (constant addition), and every continuous v
(uniform convergence as t↓0, and uniform time continuity in C(T^n)).
Time uniform continuity is on the entire nonnegative half-line. Its modulus
may depend on L and v, but not on the two times. T₀v=v and preservation of
continuous periodic functions are implicit in the operator on C(T^n).
Sup norm contraction follows from order and constant addition.

## Comparison after source reconstruction

Verdict: PASS

The note covers every bullet of Lemma 7.4, including uniform continuity on
all nonnegative times, and explicitly identifies the basic mapping facts and
sup-norm contraction as additions. It does not substitute a Lipschitz-data
special case for the source's continuous-data result.

I compared all nine signatures in Challenges/PDEBase/Control/LaxOleinikSemigroup.lean
with lean/PDEBase/Control/LaxOleinikSemigroup.lean:64,75,340,356,370,384,718,768,820.
They agree, and the note states the same hypotheses and conclusions. In particular,
monotonicity assumes continuity and periodicity of both functions; time continuity
chooses δ before t₁,t₂; and the semigroup order is T_t(T_s v).

### Binder inventory

Repeated binders are inventoried once with the target names to which they apply.
Every field of the Tonelli bundle and of the admissibility predicate is expanded.

| Binder or hypothesis | Classification | Meaning and justification |
|---|---|---|
| n : ℕ, all nine targets | standing | Finite dimension of the torus; the one-point n=0 case is also valid. |
| θ : ℝ, all targets except zero | standing | Uniform Hessian constant in eq: L weak KAM. |
| L, all targets except zero | standing | The periodic C² Lagrangian dual to the source Hamiltonian. |
| hL : IsPeriodicTonelli L θ | standing | Common source bundle, expanded in the next five rows. |
| hL.theta_pos | standing | 0<θ. |
| hL.periodic | standing | For every v, L(·,v) is invariant under every integer lattice shift. |
| hL.contDiff | standing | Joint C² regularity. |
| hL.hess_lower | standing | For all y,v,w, θ‖w‖² ≤ D²vvL(y,v)[w,w]. |
| hL.hess_upper | standing | For all y,v,w, D²vvL(y,v)[w,w] ≤ θ⁻¹‖w‖². |
| y in the Hessian fields | standing | Every position. |
| v in the Hessian and periodic fields | standing | Every velocity. |
| w in the Hessian fields | standing | Every test direction. |
| k in each IsPeriodic expansion | standing | Every k in ℤⁿ. |
| x in each IsPeriodic expansion | standing | Every position; f(x+k)=f(x). |
| L in laxOleinikSemigroup_zero | ruled (plan.md section 14, The setting) | No regularity needed at a zero-length interval; proof below. |
| u₀ in laxOleinikSemigroup_zero | ruled (plan.md section 14, The setting) | Any real-valued initial function, since the cost set at time zero is a singleton. |
| x in laxOleinikSemigroup_zero | source | Every endpoint. |
| u₀ in isPeriodic | ruled (plan.md section 14, The setting) | Any periodic initial function; invariance of the defining cost set needs no continuity. |
| hu₀_per in isPeriodic | standing | A function on the torus. |
| t : ℝ in isPeriodic | ruled (plan.md section 14, The setting) | Total-definition translation identity for all real t; only nonnegative times have the source interpretation. |
| u₀ in continuous | source | Initial continuous function on the torus. |
| hu₀_cont in continuous | source | Continuity of that initial function. |
| hu₀_per in continuous | standing | Periodicity representing a torus function. |
| t in continuous | source | Time of the operator. |
| ht in continuous | source | 0≤t, including zero. |
| v in add, mono, add_const, iSup_abs_sub_le, tendstoUniformly_zero, uniformContinuous_time | source | Arbitrary initial function in C(Tⁿ). |
| hv_cont in those six targets | source | Continuity, as in every corresponding source bullet. |
| hv_per in those six targets | standing | Spatial periodicity representing the source torus. |
| t in add, mono, add_const, iSup_abs_sub_le | source | Any operator time. |
| ht in those four targets | source | 0≤t. |
| s in add | source | Second time in the composition. |
| hs in add | source | 0≤s. |
| x in add, mono and add_const | source | Every spatial point, giving equality or inequality of functions. |
| w in mono and iSup_abs_sub_le | source | Second initial function. |
| _hw_cont in mono / hw_cont in iSup_abs_sub_le | source | Continuity of w; unused in the monotonicity proof but present in the source. |
| _hw_per in mono / hw_per in iSup_abs_sub_le | standing | Periodicity of w. |
| hvw in mono | source | Pointwise v≤w. |
| y in hvw | source | Every position in that order hypothesis. |
| c in add_const | source | Every real additive constant. |
| x in the contraction supremum | source | All torus points represented by all Euclidean lifts. |
| y in the initial-data supremum | source | All spatial points; equivalent to the torus sup norm. |
| t bound by the function in TendstoUniformly | source | Time tending to zero through nonnegative times. |
| ε in uniformContinuous_time | source | Every real accuracy. |
| 0<ε | source | Positive accuracy. |
| δ in uniformContinuous_time | source | Existential time modulus, chosen before the two times. |
| 0<δ | source | Positive modulus. |
| t₁ in uniformContinuous_time | source | Every first time. |
| t₁ ∈ Ici 0 | source | Nonnegative first time. |
| t₂ in uniformContinuous_time | source | Every second time. |
| t₂ ∈ Ici 0 | source | Nonnegative second time. |
| distance of t₁ and t₂ < δ | source | Closeness of the two times. |
| x in the time-continuity supremum | source | All spatial points, uniformly. |
| ω in the cauchyValue competitor set | source | Any velocity of an AC terminal curve. |
| CauchyAdmissible: IntervalIntegrable ω volume 0 t | source | L¹ velocity, equivalent to absolute continuity of its primitive. |
| CauchyAdmissible: IntervalIntegrable L(path,ω) volume 0 t | source | Finite-action competitor; infinite-action curves cannot lower the infimum under the Tonelli bounds. |
| r and r=cauchyAction in the defining cost set | typing | Encoding the image set of real costs for sInf. |

### Source-to-note and additional statements

Replacing the Hamiltonian assumption by the Lagrangian assumption preserves
this class: the gradient map of a uniformly strictly convex, quadratically
coercive C² function is bijective, its inverse is C¹, and the dual Hessian
has reciprocal eigenvalues. The source records the corresponding L condition
at chapter-weakkam.tex:24–30. No unrelated growth or regularity condition
has been hidden in hL.

Here are independent checks of the extra/general statements. At t=0 every
cost is u₀(x), since the path ends and starts at x and the interval integral
vanishes. The admissible cost set is nonempty even for arbitrary L,u₀,
so its infimum is exactly u₀(x). This justifies the weaker hypotheses of zero.
For periodicity, shifting a terminal point by k shifts every competing path
by k, leaves both integrands and initial costs unchanged, and preserves both
integrability conditions. Thus the cost sets are equal for every real t and
any periodic u₀, justifying the stated algebraic generalization. This does not
interpret negative t as a backwards Lax–Oleinik evolution.

For contraction, let M=sup|v−w|. Then v≤w+M and w≤v+M. Monotonicity and
constant addition give |T_t v−T_t w|≤M at every point; taking the true supremum
gives the extra theorem. To verify that the maps preserve continuity, for
fixed t>0 the direct method gives a minimizer for continuous periodic v:
coercivity controls L² velocities, initial points can be taken in a compact
fundamental cell, and uniform convergence preserves the continuous initial
cost. Such a curve is an action minimizer and has the uniform speed bound C_t.
To move its endpoint from x to x+h, replace γ(s) by γ(s)+(s/t)h. The initial
cost stays unchanged, velocities remain uniformly bounded, and periodicity
and continuity of L give a uniformly small action change as h→0. Reversing
the roles of the endpoints gives continuity of T_t v. At t=0 it is the identity.
Periodicity was already proved by translation. These are genuine mapping
properties, not assumptions built into the operator's definition.

Dynamic programming splits an AC curve at s and concatenates competitors,
with real infima justified by their lower bounds. Order compares the same
competitors, and constants translate their cost set. For Lipschitz w,
comparison with the stationary curve gives T_t w−w≤Ct. The Lipschitz
initial-cost inequality together with L≥a|v|²−K gives the reverse bound by
completing the square. Approximate a continuous periodic v uniformly by such
w and use contraction to obtain uniform convergence as t↓0.
Finally, for t₂=t₁+h with h≥0, semigroup and contraction give
sup|T_{t₂}v−T_{t₁}v|≤sup|T_hv−v|. The same modulus at zero therefore works
for every pair of nonnegative times, not just a bounded time interval.

The modulus δ may depend on ε,L,θ,n and v but not on x,t₁,t₂. No claim of a
universal modulus over all continuous initial data is present. Using ≤ε in
the conclusion instead of <ε is equivalent by applying the statement with
ε/2. The right-neighborhood filter includes t=0; the zero identity makes this
equivalent to the source's punctured right limit. All t=0, s=0 endpoints are
covered. The n=0 case is the one-point dynamics T_t v=v+tL(0,0), consistent
with every conclusion.

### Definitions, junk values and representatives

The relevant bodies are at lean/PDEBase/Spec/Control/LaxOleinikSemigroup.lean:30,
lean/PDEBase/Spec/Control/CauchyValue.lean:34,44,55,
lean/PDEBase/Spec/Control/Path.lean:36, and
lean/PDEBase/Spec/Control/PeriodicTonelli.lean:49.

Body: PASS. laxOleinikSemigroup is exactly cauchyValue; the path is anchored
at its terminal point x at time t, and the cost is integral L plus u₀ at time 0.
There is no sign reversal in the velocity or initial term.
Carrier/type: PASS for the claimed semigroup on continuous torus data and t≥0.
L¹ velocities parametrize all AC lifts. The extra finite-action condition
excludes infinite action, which cannot lower the infimum since L is uniformly
bounded below and the stationary curve gives a finite upper bound.
Representative independence: PASS. Null-set changes of ω preserve path and
cost. Shifting any lift by an integer preserves L and u₀, hence the value.
Characterization: PASS on the stated class, by AC lifting and this correspondence
of competitor costs. This is an infimum over all finite-action AC curves,
not an optimization restricted to smooth curves.
Arbitrary choice: PASS on that class. The infimum's cost set is nonempty
(stationary curve) and bounded below (t inf L + inf u₀), so sInf has its true
real value. All action integrands are explicitly integrable. C² in hL guards
the Hessian's fderiv operations. The suprema are nonempty, and bounded above
because each output is continuous and periodic, or directly by the stationary
upper bound and uniform action lower bound. Thus neither contraction nor time
continuity succeeds by an unbounded family's zero supremum.

There is a genuine totalization outside the source range. For example in
n=1, L=v²/2,u₀=0 and t<0, arbitrarily large constant velocities give costs
(t/2)v²→−∞, so the real sInf uses its fallback. The only target covering
negative times is the explicitly disclosed periodicity identity; its proof
uses equality of cost sets, which remains true, and does not infer a finite
variational value. Similarly its weaker u₀ hypothesis needs no boundedness
because it compares identical cost sets. All five printed source properties
are restricted to continuous periodic data and nonnegative times and avoid
this totalization. The note does not claim otherwise.

For non-vacuity take L=|v|²/2, θ=1/2, with v=0 or, in positive dimension,
v(x)=cos(2πx₁). In dimension one at t=1 and x=0, the straight competitor
starting at 1/2 has cost 1/8−1=−7/8, less than v(0)=1: the operator is not
the identity at positive time. Taking initial constants 0 and 1 makes contraction
an equality of nonzero sup norms. The assumptions describe standard finite-
dimensional calculus; there is no L∞ duality claim, compact-support misuse,
or L¹ weak compactness premise. All nine conclusions are readable mathematical
properties, and the full five-bullet source lemma remains present.

### Mechanical check and scope

`mfg.py coherence`, without `--write`, printed no warnings, including no
argument-free Prop warning. It exited 1 with 1,337 problems over 1,411 notes:
generated book fragments (including this note's) do not match the notes and
the ledger is out of date. No generated file was changed. The actual predicate
bodies were also inspected directly. Bibliography key
tranHamiltonJacobiEquationsTheory2021 is present at bibliography/mfgv10_nn.bib:16365;
the cited author's LaTeX was read in literature/books/Tran2021/. No source
misprint is needed. No other system's comparison was opened, and this audit
makes no claim of a new build or kernel replay.

Form validation: `mfg.py audit-form` accepted this comparison, including its verdict
and binder table. Only the four requested comparison files were written.
