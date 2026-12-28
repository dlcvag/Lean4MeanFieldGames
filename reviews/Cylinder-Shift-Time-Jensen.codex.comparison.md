# Fidelity comparison: Cylinder-Shift-Time-Jensen

## Premises reconstructed before opening Lean or challenge

There is no cited external source: the note's `sources` list is empty and its
Fidelity section explicitly calls these project lemmas, not a printed theorem.
There is no `literature/` directory in this checkout. Thus no purported source
premises or citations can be independently transcribed. The applicable authority
is the project-lemma ruling in plan.md section 7; independent mathematical proof
sketches are required below. The following is the mathematical specification to
test, recorded before opening the solution or challenge.

The setting is the finite-dimensional unit torus with Haar probability measure,
and real time with unnormalized Lebesgue measure restricted to the open interval
(0,T). Dimension is any natural number; T is any real number unless positivity
is specified. A time translation has arbitrary nonnegative displacement s, and a
space translation has arbitrary torus displacement y. Its pushforward from
(0,T-s) is the product measure on (s,T), equivalently the cylinder measure
restricted to t>s. All function statements quantify over arbitrary functions
with the indicated measurability, integrability or Lp membership; real integral
inequalities require almost-everywhere nonnegativity. Removing the terminal
strip preserves the integral when the function vanishes there almost everywhere.
Fubini for an arbitrary almost-everywhere property gives the property at almost
every time for almost every space point, not at every point. Jensen uses T>0,
real p>1, an almost-everywhere nonnegative strongly measurable real function,
and integrability of its p-th power. The density-translation assertion quantifies
over every finite signed measure and every space displacement, with pushforward
by minus y and density evaluated at plus y. Nonnegativity of the singular part
means nonnegativity on every measurable set. No constants or witnesses may be
chosen depending on an unstated auxiliary parameter.

## Verdict and scope

Verdict: PASS

All eleven statements faithfully express the explicitly declared project lemmas.
This is a fidelity verdict, not a new compilation or kernel-replay receipt.
No other system's comparison was read. The premise reconstruction above was
written before reading either Lean file. With no printed source claimed, the
source-to-note test is the project-lemma exception in plan.md section 7, rather
than an assertion of coverage of a paper. The independent arguments below justify
that exception. No external citation or misprint is being silently corrected.

## Binder and hypothesis inventory

Use M, L, I, A, S, R, E, F, J, D, N respectively for
`measurePreserving_cylinderShift`, `memLp_cylinderShift`,
`integrable_cylinderShift`, `aestronglyMeasurable_cylinderShift`,
`integral_cylinderShift_le`, `integral_cylinderMeasure_sub_le`,
`integral_cylinderMeasure_eq_sub_of_ae_zero`, `ae_ae_time_of_ae_cylinder`,
`rpow_setIntegral_Ioo_le`, `rnDeriv_map_spaceShift`, and
`singularPart_map_spaceShift_nonneg`. A row listing several theorem labels covers
that same binder in each listed theorem; it does not omit an implicit assumption.
Because these are project lemmas, their mathematical premises are classified by
the explicit ruling, not falsely attributed to an external source.

| Binder or hypothesis | Classification |
|---|---|
| M,L,I,A,S,R,E,F,D,N: `d : ℕ`, arbitrary dimension, including zero | ruled (plan.md section 7, project lemmas) |
| M,L,I,A,S,R,E,F,D,N: `T : ℝ`, arbitrary terminal time | ruled (plan.md section 7, project lemmas) |
| M,L,I,A,S,R,E: `s : ℝ`, time displacement | ruled (plan.md section 7, project lemmas) |
| M,L,I,A,S,R,E: `hs : 0 ≤ s` | ruled (plan.md section 7, project lemmas) |
| M,L,I,A,S,D,N: `y : UnitAddTorus (Fin d)`, arbitrary spatial displacement | ruled (plan.md section 7, project lemmas) |
| L,A: universe parameter of `F : Type*` | typing |
| L,A: target type `F` | ruled (plan.md section 14, target spaces; argument below) |
| L,A: `[NormedAddCommGroup F]` | ruled (plan.md section 14, target spaces; argument below) |
| L: `p : ℝ≥0∞`, including zero and infinity | ruled (plan.md section 7, project lemmas) |
| L,A: `f : ℝ × UnitAddTorus (Fin d) → F` | ruled (plan.md section 7, project lemmas) |
| L: `hf : MemLp f p (cylinderMeasure d T)` | ruled (plan.md section 7, project lemmas) |
| I,S,R: `f : ℝ × UnitAddTorus (Fin d) → ℝ` | ruled (plan.md section 7, project lemmas) |
| I,S,R: `hf : Integrable f (cylinderMeasure d T)` | ruled (plan.md section 7, project lemmas) |
| A: `hf : AEStronglyMeasurable f (cylinderMeasure d T)` | ruled (plan.md section 7, project lemmas) |
| S,R: `h0`, nonnegativity for cylinder-almost every `z` | ruled (plan.md section 7, project lemmas) |
| E: `F : ℝ × UnitAddTorus (Fin d) → ℝ` (here F is a function) | ruled (plan.md section 7, project lemmas) |
| E: `hF : Integrable F (cylinderMeasure d T)` | ruled (plan.md section 7, project lemmas) |
| E: `h0`, for almost every `z`, `T-s ≤ z.1 → F z = 0` | ruled (plan.md section 7, project lemmas) |
| F: arbitrary predicate `P : ℝ × UnitAddTorus (Fin d) → Prop` | ruled (plan.md section 7, project lemmas) |
| F: `h`, P holds cylinder-almost everywhere | ruled (plan.md section 7, project lemmas) |
| F conclusion: `x`, quantified torus-almost everywhere | ruled (plan.md section 7, project lemmas) |
| F conclusion: `r`, quantified almost everywhere for volume restricted to `(0,T)` inside the x quantifier | ruled (plan.md section 7, project lemmas) |
| J: `T : ℝ` | ruled (plan.md section 7, project lemmas) |
| J: `p : ℝ` | ruled (plan.md section 7, project lemmas) |
| J: `hT : 0 < T` | ruled (plan.md section 7, project lemmas) |
| J: `hp : 1 < p` | ruled (plan.md section 7, project lemmas) |
| J: `f : ℝ → ℝ` | ruled (plan.md section 7, project lemmas) |
| J: `hf0`, f nonnegative almost everywhere on `(0,T)` | ruled (plan.md section 7, project lemmas) |
| J: `hfm`, f a.e. strongly measurable on `(0,T)` | ruled (plan.md section 7, project lemmas) |
| J: `hfi`, integrability of `fun r => f r ^ p` on `(0,T)` | ruled (plan.md section 7, project lemmas) |
| D,N: `τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))` | ruled (plan.md section 7, project lemmas) |
| N: `hsing`, nonnegative singular part on every measurable set | ruled (plan.md section 7, project lemmas) |
| N, inside hsing: `A : Set (ℝ × UnitAddTorus (Fin d))` | ruled (plan.md section 7, project lemmas) |
| N, inside hsing: `MeasurableSet A` premise | ruled (plan.md section 7, project lemmas) |
| N: conclusion's arbitrary set `A` | ruled (plan.md section 7, project lemmas) |
| N: `hA : MeasurableSet A` | ruled (plan.md section 7, project lemmas) |
| M,L,I,A,S,R,E,D,N: point variables `z` in maps, integrals, a.e. hypotheses and a.e. conclusions | typing |
| J: integration and a.e. point variables `r` | typing |
| Definitions `cylinderMeasure d T` and `torusMeasure d`: d and T parameters as above | ruled (plan.md section 7, project lemmas; section 14, cylinder setting) |

There is no project-defined structure or bundle in these statements. In
particular, importing the cylinder specification does not introduce its
`C1PeriodicTest`, weak-derivative predicates or `SobolevGraph` as assumptions.
The project measure definitions are plain product measures, not bundles hiding
fields. Normed groups, signed measures and measurable spaces here are upstream
standard objects. The Borel, product and finite-measure instances are canonical
and impose no additional user-supplied hypothesis.

## Note against Lean and independent proof sketches

The signatures in `lean/AnalysisBase/Domains/CylinderShiftJensen.lean:46` through
line 195 agree with the eleven signatures in
`Challenges/AnalysisBase/Domains/CylinderShiftJensen.lean:29` through line 121,
including all implicit parameters and local section variables. The challenge
configuration lists all eleven targets, and its imports are Mathlib and the
cylinder specification, not the solution. The note's seven numbered assertions
cover all eleven targets with the correct directions and quantifier order.

1. **M (note 1):** Lebesgue translation maps `(0,T-s)` onto `(s,T)`.
   Spatial translation preserves normalized Haar measure. Their product map is
   measurable, and its pushforward is exactly the product measure on `(s,T)`.
   Since s is nonnegative, intersecting `(0,T)` with `{t>s}` is `(s,T)`.
   This proves both fields of the `MeasurePreserving` conclusion. The target is
   the restricted measure, not the entire height-T cylinder. These interval
   identities remain valid when T is nonpositive or s is at least T.
2. **L,I,A (note 2):** Restrict the target measure to `{t>s}` and pull back
   using M. Integrability and finite p-th norm integrals descend to a smaller
   measure; essential boundedness does too. A.e. strongly measurable functions
   admit measurable approximants, which compose with the measurable shift;
   exceptional null sets have null preimages by M. This proves the asserted
   normed-group generality without completeness, scalar multiplication or
   finite-dimensionality. It serves both scalar and vector cylinder estimates,
   as allowed by section 14. For p=0, Mathlib's `MemLp` convention reduces the
   substantive requirement to a.e. strong measurability; the pullback remains
   valid. For p=infinity it is an essential-supremum bound. Real-valued I has
   the required complete target for the Bochner integral.
3. **S,R (note 3):** Change of variables in S makes its left side the
   integral of f over `{t>s}` in the original cylinder. Nonnegativity gives
   the inequality. For R, `(0,T-s)` is a measurable subset of `(0,T)`, and
   the same monotonicity argument applies without a shift. Integrability on
   the smaller measures follows from the given integrability, not from a
   zero-valued convention for divergent integrals.
4. **E (note 4):** Split `(0,T)` at `T-s`. Its lower part gives the shorter
   cylinder, and its complement has integral zero by h0. The cutoff uses `<`
   in the restriction and `≤` in the vanishing premise, exactly complementary.
   No sign assumption is needed and none is inserted. This is a restriction
   statement, not a trace or a claim about a value at the terminal time.
5. **F (note 5):** The time and space measures are finite, hence sigma-finite.
   Swap the two factors of the product and apply the null-set form of Fubini.
   The bad set is contained in a measurable null set by the a.e. premise, so
   measurability of P itself is unnecessary. The result says almost every x
   and then almost every r, never every x or a uniform exceptional time set.
6. **J (note 6):** On the finite measure interval, nonnegativity identifies
   f^p with |f|^p almost everywhere. The supplied strong measurability and
   integrability imply f belongs to Lp. It is also integrable: for example,
   `|f| ≤ 1 + |f|^p` almost everywhere, and both terms on the right are
   integrable. Holder with 1 and q=p/(p-1) gives
   `integral f ≤ (integral f^p)^(1/p) T^(1/q)`.
   Both sides are nonnegative; raising to p yields exactly the asserted
   factor `T^(p-1)`. The proof in Lean constructs Lp membership and applies
   this same Holder argument. Its divisions have nonzero denominators since
   p>1, and the real-power bases are nonnegative. The note explicitly explains
   omission of the identity case p=1 and why infinity is not a real exponent
   in this formula; it makes no claim to formalize the infinity analogue.
7. **D,N (note 7):** Write the Lebesgue decomposition as
   `τ = g μ_T + η`, with g integrable and η singular. For the measurable
   equivalence e(t,x)=(t,x-y), the inverse is (t,x+y), and e preserves μ_T.
   Changing variables gives `e_* (g μ_T) = (g ∘ e⁻¹) μ_T`. The image of a
   singular part is singular, because e carries measurable null sets to
   measurable null sets. Uniqueness of the decomposition gives D almost
   everywhere and identifies the new singular part with `e_*η`.
   If η is nonnegative on measurable sets, `(e_*η)(A)=η(e⁻¹ A) ≥ 0` for
   every measurable A, proving N. No absolute continuity of τ is required:
   the density is that of its absolutely continuous component, with the
   singular component retained as the note explicitly explains. No support
   inside the open cylinder is assumed or needed.

None of the conclusions introduces an existential constant or witness. J's
constant is precisely `T^(p-1)`, depending only on T and p, independent of f
and dimension. The a.e. exceptional sets may depend on the given functions,
predicate or signed measure; neither the prose nor Lean asserts otherwise.

## Definitions, choice, and nonvacuity

**Body verdict: PASS.** `cylinderMeasure` in
`lean/AnalysisBase/Spec/Sobolev/Cylinder.lean:30` is exactly restricted real
volume times `torusMeasure`. The latter in
`lean/AnalysisBase/Spec/Domains/Torus.lean:24` is the finite product of unit-circle
Haar measures. The time factor has mass max(T,0), not 1. The shift maps are
written explicitly in the conclusions.

**Carrier/type verdict: PASS.** `UnitAddTorus (Fin d)` is a product of d unit
additive circles, realizing the unit lattice quotient. Cylinder functions are
functions on the ambient real-time product, integrated using its restricted
measure; they are not required to vanish outside the cylinder. Dimension zero
is a one-point spatial factor and gives valid one-dimensional time statements.

**Independence of representatives verdict: PASS.** Torus addition is defined
on quotient classes. No `torusSection` or Euclidean representative is used in
the target statements. Pullbacks preserve the appropriate null sets, and D is
an a.e. equality, the correct invariant notion for Radon–Nikodym densities.

**Characterization verdict: PASS.** Product Haar/Lebesgue measure characterizes
the intended cylinder measure. Upstream `SignedMeasure.rnDeriv` and
`singularPart` supply the actual Lebesgue decomposition for the finite cylinder
measure, rather than merely functions consistent with part of its properties.
Their formulas and integrability were inspected in
`.lake/packages/mathlib/Mathlib/MeasureTheory/VectorMeasure/Decomposition/Lebesgue.lean:119`
and line 156; the project transport proof uses uniqueness of that decomposition
in `lean/AnalysisBase/BoundedVariation/CylinderBVGlueDecomp.lean:85`.

**Arbitrary-choice/junk-value verdict: PASS.** Density representatives can
involve classical choice, but their a.e. class is unique, and spatial
translation preserves null sets. Signed-measure mapping is applied only to a
continuous measurable equivalence, so a nonmeasurable-map fallback is not
used. RN densities are integrable here; their pointwise `ENNReal.toReal`
implementation does not turn an infinite-density integral into a spurious
identity. There is no differentiation, no unjustified Bochner integral, and
no division by zero in any target.

Hypotheses are satisfiable: take d=1, T=2, s=1, y=0 and f=1 for L,I,A,S,R;
S and R then compare 1 with 2. For E take the indicator of `0<t<1`, whose
integrals on both cylinders equal 1. For F take the always-true predicate.
For J take T=2, p=2 and f=1; both sides equal 4. For D take τ with a
nonconstant bounded spatial density with respect to μ_T, and translating by
minus y shifts the density by plus y. For N a positive Dirac mass on a time
slice has nonnegative singular part and retains it after spatial translation.
These are mathematical witnesses, not newly elaborated Lean witnesses.

When T≤0 the cylinder is empty; when 0<T≤s the shorter cylinder and target
restriction in M are empty. The note explicitly describes these cases. E then
forces its integrable function to vanish almost everywhere on the original
cylinder, so it is not a false equality obtained from a divergent integral.

## Readability, weak targets, known traps, and mechanical checks

The hypotheses are ordinary measure-theoretic conditions, and the statements
serve the described translation estimates. They do not claim to prove a PDE
existence theorem or an entire printed result. All eleven announced helper
results are present, including the signed-measure conclusions. No compact
support/density assertion, L-infinity duality representation, weak L1
compactness claim or unqualified vector-valued integration theorem is involved.

`mfg.py coherence` was run without `--write`. It exited 1 and reported:

- `book/AnalysisBase/Domains/Cylinder-Shift-Time-Jensen.tex` does not match its note.
- `docs/ledger.csv` is out of date.
- This note is proved but task `CYLINDER-SHIFT-TIME-JENSEN` is open.
- The unrelated `Weak-Time-Derivative-Primitive` task is also open despite being proved.
- A global informational count lists 368 upstream declarations without notes.

It emitted no nullary-Prop or other mathematical closure warning for these
statements. The book/ledger failures and open task are record synchronization
issues, not discrepancies between the note's mathematical Statement and the
Lean signatures. They do not certify that generated publication files are
current; none was changed in this audit. No build or recording command was run.

The comparison is checked with `mfg.py audit-form`; its result is recorded below.

Validation result: `mfg.py audit-form` reported “the form is right (PASS).”
