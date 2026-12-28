# Fidelity comparison: Viscosity-Strict-Test-Equivalence

Auditor: codex. Date: 2026-12-07.

## Source reconstruction, written before opening the note or Lean

I read the author's local source in
`literature/books/Tran2021/chapter1-HJ.tex`.
The Cauchy problem at lines 231–239 is u_t + H(Du) = 0 on
ℝⁿ × (0,∞), with prescribed initial data u₀. Definition 1.5,
lines 305–331, fixes each T > 0 and takes u ∈ BUC(ℝⁿ × [0,T));
the preceding convention takes u₀ bounded, uniformly continuous and
Lipschitz. For every C¹ test function on ℝⁿ × (0,T) and every interior
contact point, a strict maximum of u − φ requires
φ_t + H(Dφ) ≤ 0; a strict minimum requires ≥ 0. Subsolutions also
satisfy u(·,0) ≤ u₀, supersolutions the reversed inequality, and
solutions satisfy both. Equality at the contact point can be obtained
by adding a constant and is expressly dispensable in the remark at
lines 333–335. The printed `H(Du)` is the recorded test-gradient
misprint: the derivation at lines 296–303 has `H(Dφ)`.

Exercise 1.3 at lines 382–384 asks to prove that replacing strict maxima
by local maxima gives the same subsolution definition. The following
paragraph, lines 386–387, also states flexibility for maxima and minima.
The quantification is over every test and every interior point; no
uniform strictness constant is stipulated. Adding |z − z₀|² to an
upper test (subtracting it for a lower test) preserves its first jet
and makes local contact strict. Consequently this equivalence itself
does not use continuity or boundedness of u, regularity of H, or initial
data: those are the ambient solution class and Cauchy conditions,
which are unchanged on both sides. Its proof is local on an open
space-time set. These premises were written before reading the note,
challenge, or production declarations.

## Verdict and comparison

Verdict: PASS

The three equivalences faithfully express the strict-touching convention
of Definition 1.5 and its normalization remark, combined with the local
extremum equivalence explicitly requested in Exercise 1.3. The note
accurately discloses the time-dependent Hamiltonian, open time set,
global C¹ tests and separation of the interior PDE predicate from the
Cauchy data and BUC class. These are genuine equivalences of the
interior tests, not claims that the full Cauchy conditions follow from them.

The citation `tranHamiltonJacobiEquationsTheory2021` is present in
`bibliography/mfgv10_nn.bib`. Source lines 316–335 match the cited
Definition 1.5 and normalization remark; lines 382–387 directly support
the strict/local comparison. The source's test-gradient misprint is
recorded as `TRAN-DEF-TEST-GRADIENT` and row 1 in the misprint register.
The note's correction is confirmed by the derivation at lines 296–303.

I read the three production declarations in
`lean/PDEBase/HamiltonJacobi/ViscosityStrictTest.lean`, lines 82–194,
their challenge, and `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean`.
Whitespace-normalized textual comparison finds all three target
signatures identical in production and challenge. Every test is
universally quantified; both sides test at every t₀ ∈ I and x₀,
the lower sign is reversed correctly, and the solution theorem is
exactly the conjunction of the two tests. There is no initial-value
condition hidden in either side, as the note says.

## Binder and hypothesis table

Rows marked common apply independently to each of the three declarations
and to both conjuncts in the solution equivalence. The imported predicates
are definitions, not structures; their full quantified contents are
listed below, so no bundle field is concealed.

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| Common `d : ℕ` | standing | Finite real Euclidean dimension. |
| Common `I : Set ℝ` | ruled (plan.md, section 14, The setting; docs/SPEC_CHANGES.md, 3 December 2026 viscosity entry) | The local argument applies to any open time set; interval (0,T) is the source case. |
| Common `hI : IsOpen I` | standing | Every source test point is interior to the open space-time domain. |
| Common `H : ℝ → ℝᵈ → (ℝᵈ →L[ℝ] ℝ) → ℝ` | ruled (plan.md, section 14, The setting) | The disclosed extension to H(t,x,p) preserves the first jet exactly; proof below. |
| Common unrestricted `u : ℝ × ℝᵈ → ℝ` | ruled (plan.md, section 14, The setting) | The equivalence of tests does not use BUC or initial data; the note explicitly keeps those separate. |
| Each strict-test `φ : ℝ × ℝᵈ → ℝ` | source | Every scalar C¹ test function. |
| Each strict-test `ContDiff ℝ 1 φ` | ruled (plan.md, section 14, The setting) | Global C¹ in place of C¹ on the open domain; localization with an interior cutoff gives the same tests. |
| Each strict-test `t₀ : ℝ` | source | Arbitrary time of contact. |
| Each strict-test `t₀ ∈ I` | source | Contact is interior to the domain. |
| Each strict-test `x₀ : ℝᵈ` | source | Arbitrary spatial contact point. |
| Each strict-test `u (t₀,x₀) = φ (t₀,x₀)` | source | Definition 1.5's normalization, dispensable by Remark 1.6. |
| Upper `p` in the punctured-neighbourhood condition | source | Every nearby point distinct from the contact point. |
| Upper strict condition `u p − φ p < u (t₀,x₀) − φ (t₀,x₀)` | source | Strict local upper contact; Exercise 1.3 and following convention justify the local reading. |
| Lower `p` in the punctured-neighbourhood condition | source | Every nearby point distinct from the contact point. |
| Lower strict condition `u (t₀,x₀) − φ (t₀,x₀) < u p − φ p` | source | Strict local lower contact. |
| `IsViscositySubsolution` parameter `d` | typing | Same concrete finite-dimensional type as in the theorem. |
| `IsViscositySubsolution` parameter `I` | typing | The theorem's time domain, with no additional condition. |
| `IsViscositySubsolution` parameter `H` | typing | The theorem's Hamiltonian. |
| `IsViscositySubsolution` parameter `u` | typing | The theorem's function. |
| Subsolution definition's universally quantified `φ` | source | Every upper test, not a selected test. |
| Subsolution definition's `ContDiff ℝ 1 φ` | ruled (plan.md, section 14, The setting) | Global C¹ convention, equivalent to local-domain C¹ by the cutoff proof below. |
| Subsolution definition's `t₀` | source | Every contact time. |
| Subsolution definition's `t₀ ∈ I` | source | Interior time. |
| Subsolution definition's `x₀` | source | Every spatial point. |
| Subsolution definition's `IsLocalMaxOn (u − φ) (I ×ˢ univ) (t₀,x₀)` | ruled (docs/SPEC_CHANGES.md, 3 December 2026 viscosity entry) | Relative extrema were explicitly ruled; on open I they equal ambient extrema. The non-strict version is Exercise 1.3. |
| `IsViscositySupersolution` parameter `d` | typing | Same finite Euclidean dimension. |
| `IsViscositySupersolution` parameter `I` | typing | Same time domain. |
| `IsViscositySupersolution` parameter `H` | typing | Same Hamiltonian. |
| `IsViscositySupersolution` parameter `u` | typing | Same function. |
| Supersolution definition's universally quantified `φ` | source | Every lower test. |
| Supersolution definition's `ContDiff ℝ 1 φ` | ruled (plan.md, section 14, The setting) | Same global C¹ convention and localization. |
| Supersolution definition's `t₀` | source | Every contact time. |
| Supersolution definition's `t₀ ∈ I` | source | Interior time. |
| Supersolution definition's `x₀` | source | Every spatial point. |
| Supersolution definition's `IsLocalMinOn (u − φ) (I ×ˢ univ) (t₀,x₀)` | ruled (docs/SPEC_CHANGES.md, 3 December 2026 viscosity entry) | Relative and ambient local minima agree on the open domain. |
| `IsViscositySolution` parameter `d` | typing | Same dimension. |
| `IsViscositySolution` parameter `I` | typing | Same domain. |
| `IsViscositySolution` parameter `H` | typing | Same Hamiltonian. |
| `IsViscositySolution` parameter `u` | typing | Same function. |
| Solution definition's subsolution conjunct | source | Definition 1.5(c) requires the upper test. |
| Solution definition's supersolution conjunct | source | Definition 1.5(c) also requires the lower test. |

The canonical normed and real vector-space instances, product projections,
continuous-linear-map composition and the inclusion `inr` are typing
data, not extra hypotheses. The covector momentum is canonically
identified with the source's Euclidean gradient by Riesz duality.

## Independent proof sketch and dependencies

Since I is open, I × ℝᵈ is a neighbourhood of every tested point;
relative and ambient local extrema coincide. A strict local extremum
implies a non-strict local extremum. Conversely, write z₀ = (t₀,x₀)
and start with any upper test φ. Set

ψ(t,x) = φ(t,x) + u(z₀) − φ(z₀) + (t − t₀)² + |x − x₀|².

This C¹ function equals u at z₀; u − ψ has a strict local maximum
there, because the added quadratic is positive away from z₀. Its full
derivative at z₀ equals Dφ(z₀). Hence both its time derivative and
its spatial covector are unchanged, so evaluating any H(t₀,x₀,·)
gives precisely the original inequality. Subtracting the quadratic gives
the lower case. Conjoining the equivalences gives the solution case.
This proves the disclosed extension to arbitrary H(t,x,p), arbitrary u,
and arbitrary open I without continuity, boundedness or an equation
assumption smuggled into the hypotheses.

A C¹ function on the open space-time domain can be multiplied by a
smooth cutoff supported in a ball compactly contained in that domain,
equal to one near z₀, and extended by zero. It is globally C¹ and
has the same contact and first jet near z₀. Thus the global-test
convention does not weaken the PDE predicate. If the source's word
"strict" is instead read globally, in its BUC class a local strict
upper test can additionally be blended outside a smaller neighbourhood
with a constant strictly above the global bound of u; the lower case
uses a constant below it. This establishes the source equivalence.
I do not assert that arbitrary unbounded, discontinuous u must have a
global C¹ majorant: the target uses strict *local* contact explicitly.

There are no existential constants in these conclusions. The auxiliary
normalization constant depends on u, φ and z₀; the strictifying quadratic
has fixed coefficient one and depends only on z₀. Cutoffs may depend
on I and the chosen point. None is asserted to be uniform in the
test, and none changes the derivative being tested.

## Definition checks, vacuity and known traps

Body: PASS — the imported subsolution and supersolution predicates are
exactly universal upper and lower C¹ test inequalities with the right
sign, and `IsViscositySolution` is their conjunction. Carrier/type:
PASS — real-valued functions on finite-dimensional real space-time,
with momenta represented as real continuous linear functionals.
Representative independence: PASS — no quotient representatives occur;
relative extrema depend only on u in I × ℝᵈ, and openness makes the
strict ambient formulation equally independent of outside values.
Characterization: PASS — after attaching the BUC and initial conditions
separately, these are precisely the source's interior viscosity tests;
the note does not claim they alone characterize the full Cauchy problem.
Arbitrary choice: PASS — there is no selected jet, canonical touching
function, fallback supremum, or `Classical.choose` in the predicates.

Every `fderiv` in the statement is applied to a globally C¹ test, so
it is the genuine derivative. The expression on `(1,0)` is its time
derivative; composition with `inr` is its derivative in spatial
directions. There is no derivative of u to become zero by a fallback,
nor any integral or division in the target.

For a nonvacuous case take d = 1, I = (0,1), H = 0 and u = 0.
The zero function is a solution, and the upper and lower strict tests
±((t − t₀)² + x²) at (t₀,0) demonstrate actual strict contacts;
the tested derivatives vanish there. An empty I makes both sides
vacuously true, as it should for an equation on an empty domain. The
statement includes nonempty intervals and does not infer their
existence. Dimension zero still has a nontrivial time direction and
the same argument works. At a point without an upper test both upper
conditions can be empty; the quadratic argument shows that this is
the same notion on both sides, not an omitted test class.

Readability: all hypotheses are standard local calculus conditions.
Weak-target check: the result gives both implications for subsolutions,
supersolutions and solutions; no comparison theorem or regularity
conclusion is being replaced by this definitional bridge. Initial data
and BUC are visibly outside its scope. The known restricted-measure
compact-support, L∞ duality and L¹ weak-compactness traps do not occur.
The localization proof uses actual support contained in the open
domain; the scalar target and finite-dimensional Euclidean source
supply all required vector-space structure.

## Mechanical warnings and validation

The parent auditor verified a current export by comparing
`project.input_hash` with `.lake/build/lean4mfg/inputs.sha` before
running the read-only `mfg.check_coherence(root, False)` implementation
used by the CLI. No warning or problem names this note or its three
statements. `coherence.disguised_theorems` on the audited set returns
an empty list, so there is no argument-free Prop definition warning
to dismiss. All requested declarations are in the export. Whole-tree
coherence exits 1 because `docs/ledger.csv` is stale, and also reports
the generic backlog of 426 upstream declarations without notes.
Neither is a warning against these equivalences; no claim is made that
the global gate passed. The ledger and all other records were left
unchanged.

Required form check: `python3 'tools/mfg.py' audit-form reviews/Viscosity-Strict-Test-Equivalence.codex.comparison.md`
reports `the form is right (PASS)`.
