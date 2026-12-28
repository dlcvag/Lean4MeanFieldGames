# Fidelity audit: Cylinder-Sobolev-Max

## Source premises reconstructed before inspecting the Lean files

Source: Evans and Gariepy, Measure Theory and Fine Properties of Functions,
revised edition (2015), bibliography key evansgariepy2015. Read the local main
checkout's literature/books/foundations/EvansGariepy2015.pdf, printed pp. 143–144
and 153–155 (Theorem 4.4 on PDF page 169, also visually inspected).
Chapter 4 fixes an arbitrary open U in Euclidean R^n. Functions are real valued,
identified almost everywhere for Lebesgue measure. Definition 4.1 quantifies over
every compactly supported C^1 test in U: f and each proposed derivative are
locally integrable and satisfy integration by parts. Definition 4.2 requires f
and every first weak derivative in L^p(U). Section 4.2.2 assumes 1 <= p < infinity.
Theorem 4.4(iii) quantifies over every f in W^{1,p}(U): f^+, f^- and |f| belong
to the same space, with Df^+ = Df on {f>0} and zero on {f<=0}, almost everywhere.
Item (iv) asserts Df=0 almost everywhere on {f=0}. No positivity of f, zero
boundary trace, boundedness of f, or smoothness of f is assumed. The boundedness
hypothesis in item (i) belongs only to the product rule. There are no numerical
constants or chosen witnesses in (iii)/(iv); derivatives are determined a.e.
A maximum rule is a consequence, not a separately printed assertion: apply (iii)
to v-u and add u. Single-direction locally integrable versions, a periodic
cylinder, p=infinity and zero spatial dimension require justification beyond
the printed statement. These will be assessed under plan.md section 14.

Process disclosure: the maximum note (including its generated signature) was opened
while locating its citation, before this source reconstruction. No Lean source or
challenge had been opened. This is an ordering deviation from the requested workflow.

## Source against note; note against Lean; witness dependence

Verdict: PASS

The note accurately labels this as a project lemma derived from Theorem 4.4(iii),
not a transcription or the product rule. Its full quantified statement matches
the Lean/challenge: arbitrary graph elements u,v at the same d,T,p, existence of
one graph element w with the maximum value, and every derivative direction with
u's derivative on {v<=u} and v's derivative on {u<v}. No norm bound or uniform
constant is claimed or lost. The witness may depend on d,T,p,u,v; it is
w=u+(v-u)^+. Its value and every derivative class are fixed a.e., so this is not
an arbitrary witness with unrelated derivatives. On the tie set, the derivative
of v-u is zero a.e.; the <= branch is valid. The proof sketch below establishes
the permitted endpoint and cylinder extensions rather than importing them from
the finite-p printed theorem. T<=0 and d=0 are handled as described below.

Citation correction only: the production theorem's docstring still cites 4.4(i),
which is the bounded-product rule. The note explicitly corrects this to (iii),
and the asserted mathematical statement is correct. This does not create an
extra hypothesis or weaken its target. No source misprint was found.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Meaning |
|---|---|---|
| d : ℕ | ruled (pending_decisions.md, D3; plan.md section 14) | Finite periodic spatial dimension, including zero. |
| T : ℝ | ruled (pending_decisions.md, D3) | Finite open time interval, with the empty-interval convention for T <= 0. |
| p : ℝ≥0∞ | ruled (plan.md section 14, Exponents and Endpoints) | Finite source exponents and the valid infinity endpoint. |
| [Fact (1 ≤ p)] / its out field | source | The lower exponent bound; Fact only packages its proof. |
| u : SobolevGraph d T p | source | First arbitrary Sobolev input to the derived maximum rule. |
| v : SobolevGraph d T p | source | Second arbitrary Sobolev input. |
| u.val : Jet d T p | typing | A tuple of native Lp classes, not an extra regularity condition. |
| v.val : Jet d T p | typing | Same tuple encoding for the second function. |
| u.property : u.val ∈ weakGraph | source | All first weak integration-by-parts identities. |
| v.property : v.val ∈ weakGraph | source | All first weak integration-by-parts identities. |
| Jet index k : Option (Option (Fin d)) | typing | none is the value, some none time, some (some i) space. |
| Each value and derivative coordinate : CylinderLp d T p | source | Lp membership of the function and all weak derivatives. |
| weakGraph direction i : Option (Fin d) | typing | Enumerates time and spatial equations. |
| weakGraph test subtype .val : C1PeriodicTest d | ruled (pending_decisions.md, D3) | All admissible tests, expanded below. |
| weakGraph test subtype .property : i = none → φ.InteriorTime T | ruled (pending_decisions.md, D3) | Zero faces required only for the time equation. |
| weakGraph kernel membership for every direction and test | source | Integral of derivative times test plus value times test derivative equals zero. |
| ∃ w : SobolevGraph d T p | source | The maximum supplied by the positive-part consequence. |
| w.val : Jet d T p | typing | Output tuple of Lp classes. |
| w.property : w.val ∈ weakGraph | source | Output has every genuine weak derivative; same fields as above. |
| ∀ dir : Option (Fin d) | typing | Every derivative component in the conclusion. |
| z in each almost-everywhere equality | standing | Point in the measured domain; equality is a.e., not at every representative value. |
| C1PeriodicTest.toFun | typing | A globally defined real Euclidean-extension test. |
| C1PeriodicTest.contDiff : ContDiff ℝ 1 toFun | standing | C1 regularity of source tests; global extension is the D3 representation. |
| C1PeriodicTest.periodic : ∀ t, IsPeriodic (toFun (t, ·)) | ruled (pending_decisions.md, D3) | Periodic spatial testing on the torus. |
| IsPeriodic quantifiers k : Fin d → ℤ and x | typing | Every integer translate of every Euclidean point. |
| IsPeriodic equation φ(t,x+k)=φ(t,x) | ruled (pending_decisions.md, D3) | Period one in each spatial coordinate. |
| InteriorTime first conjunct VanishesAt 0 | ruled (pending_decisions.md, D3) | φ(0,x)=0 for every x. |
| InteriorTime second conjunct VanishesAt T | ruled (pending_decisions.md, D3) | φ(T,x)=0 for every x. |
| VanishesAt quantifier x : EuclideanSpace ℝ (Fin d) | typing | The face condition is uniform in space. |


## Definitions, equivalence and independent proof of the extensions

Inspected `lean/AnalysisBase/Spec/Sobolev/Cylinder.lean` and
`lean/AnalysisBase/Spec/Domains/Torus.lean`, including the test structure, section,
derivative bodies, measure and graph kernels. Cylinder measure is restricted
Lebesgue time times normalized product Haar measure on the unit torus. For T>0
it has mass T. The graph uses all kernels of the genuine integral pairings;
`CylinderLp` is native `Lp`, and `Jet` just records value/time/spatial components.
Finite measure and p>=1 imply L1 of every graph component, including p=infinity.
There is no hidden positivity, full-gradient assumption in the directional
predicates, zero trace of the input, or conclusion assumed as a bundle field.

Here is an independent mathematical justification of the D3/section-14 setting,
not an appeal to the existing Lean proof. Distributional differentiation in one
coordinate with f,g in L1 implies, by Fubini and separated tests from a countable
dense test family, that almost every line in that coordinate is W^{1,1} with
absolutely continuous representative and derivative g. For a spatial coordinate
use local torus charts and periodic lines; the weak equation enforces periodic
matching, so there is no seam jump. For time use the interval (0,T). The chain
rule on these lines for smooth approximations to s^+ with derivative bounded by
one gives (f^+)'=1_{f>0}g by dominated convergence; the approximations can have
derivative zero at s=0. Negation gives (f^-)'=-1_{f<0}g, and addition gives the
absolute-value rule. Since f=f^+-f^-, uniqueness gives g=0 a.e. on {f=0}.
Fubini then returns each cylinder equation. This uses only the selected weak
derivative, not the other coordinate derivatives. Bounds |f^+|<=|f| and
|1_{f>0}g|<=|g| give all Lp claims, including p=infinity, directly.

The D3 test class characterizes the usual interior derivative. It contains
compactly supported interior C1 tests (after periodic chart extension), so its
equations imply the distributional equations. Conversely the a.e. absolutely
continuous lines just obtained satisfy integration by parts against global C1
tests vanishing at both time faces, with zero boundary term. Spatial tests need
no time-face restriction: integration by parts is along a periodic spatial line.
Thus the larger-looking test class imposes no spurious input trace condition.
This also explains the extension from Euclidean open sets and why it serves
cylinder truncation and comparison arguments authorized in plan.md section 14.

Definition subchecks (of dependencies, not new definition targets): body PASS;
carrier/type PASS; independence of representatives PASS; characterization PASS;
arbitrary-choice check PASS. `torusSection` picks the Ioc unit-cell representative,
but periodic tests and their derivatives are invariant under integer shifts.
Native Lp representatives and input null-set modifications change every displayed
formula only on null sets. The selected representative therefore cannot change
the theorem. No `Classical.choose` witness is an extra assumption.

## Vacuity, junk values, readability and known traps

The zero input with zero derivative satisfies every hypothesis. For T>0,
f(t,x)=t-T/2 with time derivative 1 gives a nonconstant time example whose
positive part really changes derivative; smooth periodic sine functions give
nonconstant spatial examples when d>=1. For T<=0 the measure is zero: the a.e.
claims and pairings are legitimately trivial. For d=0 the time direction remains
and spatial quantifiers over Fin 0 are empty. These degeneracies do not make the
positive-time, positive-dimension theorem vacuous.

`fderiv` is applied only to bundled C1 tests, so its nondifferentiability fallback
cannot fire. Tests and their first derivatives are bounded on the compact closed
time interval times unit cell; multiplying them by L1 input/derivative is
integrable. All displayed integrals are consequently genuine, not zero defaults.
There is no division in the headline predicates or conclusions. The graph's
conjugate-exponent pairing is valid even for p=1 and p=infinity; pairing with a
bounded test on this finite measure space does not identify the dual of L∞ with
L1. No weak compactness of bounded L1 sequences, vector-valued target issue,
or support-relative-to-a-restricted-measure shortcut is used. Time-face vanishing
is imposed explicitly on tests, rather than being inferred from compact support
in the ambient cylinder. Every hypothesis translates into standard real Sobolev
language. These are genuine truncation/locality targets, not existence theorems
replaced by assumptions or weaker preliminary lemmas.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with `1078 notes, 0 problems`.
It printed no warning for this note, and no no-argument Prop warning for its
statement closure. The warnings it did print concern unrelated open tasks, and
its 426-upstream-notes notice is global. Direct inspection also found no fixed
unproved proposition hidden in the relevant definitions. Read the production
signature in `lean/AnalysisBase/Sobolev/CylinderLattice.lean` and the independent
`Challenges/AnalysisBase/Sobolev/CylinderLattice.lean`: their hypotheses and
conclusions agree. This was a fidelity audit; no new compilation or kernel replay
was performed. No other auditor's comparison or seeded fixture was read.
