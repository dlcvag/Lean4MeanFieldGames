# Fidelity comparison: viscosity terminal-time extrema

Auditor: codex. Source reconstruction below was written before opening this note,
its Lean declarations, or its challenge. No other comparison was consulted.

## Source premises and quantifiers, reconstructed first

Source: Tran, *Hamilton–Jacobi Equations: Theory and Applications*, author's
LaTeX `literature/books/Tran2021/chapter1-HJ.tex`, read from the main checkout
at `literature/books/Tran2021/`.
The worktree itself has no `literature/` directory.

The section's Cauchy equation (1031–1038) is u_t + H(x,Du)=0 on
R^n × (0,infinity), with prescribed initial data. Its standing Hamiltonian
assumption (1039–1046) is that there EXISTS C > 0 such that for ALL
x,y,p,q, |H(x,p)-H(y,p)| <= C(1+|p|)|x-y| and
|H(x,p)-H(x,q)| <= C|p-q|. In particular H is continuous.
The viscosity convention (Definition 1.5, 310–331) uses BUC solutions on
finite time slabs and C1 touching tests, with an initial inequality.
The printed use of Du in that definition is corrected by its preceding
derivation (296–303) and the terminal lemma's own Dphi formula.

Lemma 1.22 (1050–1056) fixes an ARBITRARY T > 0, an ARBITRARY viscosity
subsolution u, and an ARBITRARY C1 test phi on R^n × [0,T]. If u-phi
has a strict maximum at ANY (x0,t0) in R^n × (0,T], the subsolution
inequality phi_t(x0,t0)+H(x0,Dphi(x0,t0)) <= 0 still holds, including
at t0=T. No normalization of the test value is assumed. The conclusion
has no existential constant or witness. The proof (1059–1078) uses the
penalty epsilon/(T-t), puts nearby maxima at t<T, drops its nonnegative
time derivative, and passes to the limit using continuity. It uses only
local continuity of u and H near the chosen maximum, not global
boundedness, the initial data, or the Lipschitz structural estimates.
A supersolution minimum follows by applying the same argument to -u,
-phi and the Hamiltonian (x,p) -> -H(x,-p). The conjunction for solutions
is then immediate. These are justified sign-dual corollaries; only the
subsolution maximum is explicitly printed in Lemma 1.22.

## Secondary citation check

After the source-first Tran reconstruction above, I checked the note's
additional citation directly in `literature/books/foundations/Evans2010.pdf`
in the main checkout. Printed pp. 586–587 (PDF pages 597–598) contain
Section 10.2's lemma “Extrema at a terminal time”. It states both the
local maximum and local minimum versions for a BUC viscosity solution.
The standing assumption that H is continuous is on printed p. 581. The
structural Lipschitz assumptions are introduced only after this lemma on
p. 587, so they are not needed for Evans's version. The continuity-only
Hamiltonian hypothesis in Lean therefore has a direct source. Both
bibliography keys in the note exist in `bibliography/mfgv10_nn.bib`.
Tran's local/strict equivalences are explicitly allowed after Exercises
1.2–1.3, `chapter1-HJ.tex` 382–387. This supports local tests without
normalizing their values. The recorded `TRAN-DEF-TEST-GRADIENT` correction
is consistent with both sources and the formula in Lemma 1.22 itself.

## Binder and hypothesis inventory

Each shared binder below occurs in all three targets. Rows qualified
“max”, “min”, or “combined” identify the remaining occurrences separately.
The interior viscosity predicates are expanded after the target binders;
there is no further project-defined structure or bundle in the closure.

| Binder or hypothesis | Classification | Explanation |
| --- | --- | --- |
| `d : ℕ` (all three targets) | standing | Finite Euclidean spatial dimension. Zero dimension causes no pathology. |
| `T : ℝ` (all three targets) | source | Arbitrary terminal time. |
| `hT : 0 < T` (all three targets) | source | The source explicitly fixes T>0. |
| `H₀ : (ℝᵈ →L[ℝ] ℝ) → ℝᵈ → ℝ` (all three targets) | typing | Source Hamiltonian in the isometrically equivalent Euclidean dual representation, momentum first as in Evans. |
| `hH₀ : Continuous (Function.uncurry H₀)` (all three targets) | standing | Evans p. 581 assumes joint continuity of H before Section 10.2; Tran's standing Lipschitz estimates also imply it. |
| `u : ℝ × ℝᵈ → ℝ` (all three targets) | source | The unknown; ambient values outside the specified time cylinder are irrelevant. |
| `hu : ContinuousOn u (Ioc 0 T ×ˢ univ)` (all three targets) | ruled (plan.md, section 14, The setting and Several sources) | Disclosed weakening of BUC to continuity on the half-open slab. The local compactness proof below verifies it. |
| `hsub : IsViscositySubsolution (Ioo 0 T) (fun _ x p => H₀ p x) u` (max) | source | Tran's subsolution PDE; initial conditions are separated and unnecessary here. |
| `hsup : IsViscositySupersolution (Ioo 0 T) (fun _ x p => H₀ p x) u` (min) | source | Evans's minimum clause, using only the supersolution half. |
| `hsol : IsViscositySolution (Ioo 0 T) (fun _ x p => H₀ p x) u` (combined) | source | Evans's solution hypothesis. |
| `φ : ℝ × ℝᵈ → ℝ` (max) | source | Arbitrary test function. |
| `hφ : ContDiff ℝ 1 φ` (max) | ruled (plan.md, section 7, Restricted statements and project lemmas) | The Statement explicitly uses globally C1 tests and Fidelity identifies the source's up-to-boundary domain; local extension justifies the use. |
| `t₀ : ℝ` (max) | source | Arbitrary contact time. |
| `ht₀ : t₀ ∈ Ioc 0 T` (max) | source | Strictly positive, terminal endpoint included. |
| `x₀ : ℝᵈ` (max) | source | Arbitrary spatial point. |
| `hmax : IsLocalMaxOn (u-φ) (Ioc 0 T ×ˢ univ) (t₀,x₀)` (max) | source | Evans's local maximum form, stronger than Tran's printed strict global maximum. |
| `φ : ℝ × ℝᵈ → ℝ` (min) | source | Arbitrary test function. |
| `hφ : ContDiff ℝ 1 φ` (min) | ruled (plan.md, section 7, Restricted statements and project lemmas) | Same explicitly disclosed test class. |
| `t₀ : ℝ` (min) | source | Arbitrary contact time. |
| `ht₀ : t₀ ∈ Ioc 0 T` (min) | source | Strictly positive, terminal endpoint included. |
| `x₀ : ℝᵈ` (min) | source | Arbitrary spatial point. |
| `hmin : IsLocalMinOn (u-φ) (Ioc 0 T ×ˢ univ) (t₀,x₀)` (min) | source | Evans's local minimum clause. |
| `φ : ℝ × ℝᵈ → ℝ` (combined, maximum conjunct) | source | Every test in the maximum conclusion. |
| `ContDiff ℝ 1 φ` (combined, maximum conjunct) | ruled (plan.md, section 7, Restricted statements and project lemmas) | Same explicitly disclosed test class. |
| `t₀ : ℝ` (combined, maximum conjunct) | source | Every contact time. |
| `t₀ ∈ Ioc 0 T` (combined, maximum conjunct) | source | Correct half-open time interval. |
| `x₀ : ℝᵈ` (combined, maximum conjunct) | source | Every spatial point. |
| `IsLocalMaxOn (u-φ) (Ioc 0 T ×ˢ univ) (t₀,x₀)` (combined) | source | Local maximum relative to the slab. |
| `φ : ℝ × ℝᵈ → ℝ` (combined, minimum conjunct) | source | Every test in the minimum conclusion. |
| `ContDiff ℝ 1 φ` (combined, minimum conjunct) | ruled (plan.md, section 7, Restricted statements and project lemmas) | Same explicitly disclosed test class. |
| `t₀ : ℝ` (combined, minimum conjunct) | source | Every contact time. |
| `t₀ ∈ Ioc 0 T` (combined, minimum conjunct) | source | Correct half-open time interval. |
| `x₀ : ℝᵈ` (combined, minimum conjunct) | source | Every spatial point. |
| `IsLocalMinOn (u-φ) (Ioc 0 T ×ˢ univ) (t₀,x₀)` (combined) | source | Local minimum relative to the slab. |
| `I`, specialized to `Ioo 0 T`, in each interior viscosity predicate | source | The PDE is tested on the open interior only. |
| `H`, specialized to `fun _ x p => H₀ p x`, in each interior predicate | source | Autonomous Hamiltonian; no time dependence is introduced by the specialization. |
| The ignored time variable bound in the Hamiltonian specialization | typing | General library predicate's time argument. |
| `x` bound in the Hamiltonian specialization | typing | Position argument. |
| `p` bound in the Hamiltonian specialization | typing | Momentum argument. |
| `u` in each interior predicate | source | The same solution as in the target. |
| `IsViscositySolution`'s subsolution conjunct | source | Both inequalities define a solution. |
| `IsViscositySolution`'s supersolution conjunct | source | Both inequalities define a solution. |
| `ψ : ℝ × ℝᵈ → ℝ` in the interior subsolution definition | source | Every interior test function. |
| `ContDiff ℝ 1 ψ` in the interior subsolution definition | ruled (plan.md, section 7, Restricted statements and project lemmas) | Same explicit global C1 test convention; local tests extend near the contact point. |
| `s : ℝ` in the interior subsolution definition | source | Every interior contact time. |
| `s ∈ Ioo 0 T` in the interior subsolution definition | source | Strict interior membership. |
| `y : ℝᵈ` in the interior subsolution definition | source | Every spatial contact point. |
| `IsLocalMaxOn (u-ψ) (Ioo 0 T ×ˢ univ) (s,y)` | source | The maximum test defining an interior subsolution. |
| `ψ : ℝ × ℝᵈ → ℝ` in the interior supersolution definition | source | Every interior test function. |
| `ContDiff ℝ 1 ψ` in the interior supersolution definition | ruled (plan.md, section 7, Restricted statements and project lemmas) | Same explicit global C1 test convention. |
| `s : ℝ` in the interior supersolution definition | source | Every interior contact time. |
| `s ∈ Ioo 0 T` in the interior supersolution definition | source | Strict interior membership. |
| `y : ℝᵈ` in the interior supersolution definition | source | Every spatial contact point. |
| `IsLocalMinOn (u-ψ) (Ioo 0 T ×ˢ univ) (s,y)` | source | The minimum test defining an interior supersolution. |
| Bound point in `(fun p => u p - φ p)` and in its interior-test counterpart | typing | Pointwise subtraction, not an added mathematical parameter. |

## Source against note, and note against Lean

The note describes the actual more local result and explicitly lists all
changes from Tran: nonstrict local extrema, global C1 tests, continuity
instead of BUC, no initial condition, and the supersolution/solution forms.
Its comparison with Evans is accurate: Evans prints both signs at local
extrema. The exact C1-up-to-the-boundary test carrier in Tran is not claimed
to have been formalized. This is a disclosed test-class restriction under
plan.md section 7, with a local extension argument as given below, rather
than a hidden strengthening of a premise.

All three current signatures in
`lean/PDEBase/HamiltonJacobi/ViscosityTerminal.lean` (117–131, 395–409,
459–477) match the corresponding challenge signatures and the handwritten
Statement. In particular, `hsub`/`hsup` use `(0,T)`, while continuity,
contact membership, and extrema use `(0,T]`. Time zero is excluded and
terminal time is included. The spatial projection
`(fderiv ℝ φ (t₀,x₀)).comp (ContinuousLinearMap.inr ...)` evaluates the
true derivative on `(0,v)`, and evaluation on `(1,0)` gives the time
partial. The Hamiltonian argument order matches the prose's `H₀(D_x φ,x)`.
Neither differentiation of u nor a value-normalization premise has slipped
into any target. The combined theorem quantifies all tests separately in
its two conjuncts and is not merely a single-test consequence.

## Independent proof and dependence of quantities

At an interior contact time there is a neighbourhood inside `(0,T)`, so
the relative contact is an ordinary local contact and the defining
inequality applies. At T, replace φ near the contact by
φ+(t-T)^2+|x-x0|². This keeps its value and first derivative at the contact
unchanged and makes a nonstrict local maximum strict. Choose a small closed
half-ball with time coordinate bounded below by a positive number; u is
continuous on this compact set. Subtracting epsilon/(T-t) from u-φ pushes
maximizers away from T. For small epsilon they also stay off the artificial
spatial and lower-time boundary because of the strict gap. A maximizer
therefore lies in the open PDE cylinder; all cluster points converge to
the original contact as epsilon tends to zero. The penalty is smooth near
each such interior maximizer and can be cut off to give an allowed global
C1 test. The viscosity inequality contains the additional nonnegative
quantity epsilon/(T-t)^2. Drop it and use joint continuity of H₀ and the
first derivative of φ to pass to the limit. Only compact-neighbourhood
continuity was used; BUC and data at time zero were not used.

For the minimum version, replace u and φ by their negatives and use
`Hneg(p,x) = -H₀(-p,x)`, which is continuous. The maximum inequality for
these functions is the negative of the claimed minimum inequality. A
solution satisfies both hypotheses, so both universal conclusions follow.

For a C1 test defined up to T, its germ extends across T. For example,
locally the extension for positive s can be taken as
`3 φ(T-s,x) - 2 φ(T-2s,x)` at time T+s: values, spatial derivatives, and
time derivatives match at s=0. Then a cutoff gives a global C1 extension
agreeing near the contact. At interior times only the cutoff is needed.
Thus the global test carrier does not remove a mathematical case locally,
although the source's literal up-to-boundary carrier is not the formal one.

There is no existential constant in any conclusion. The proof's half-ball,
cutoff, strictification, and sequence can depend on u, φ, T, and the contact
point; the sources impose no uniformity on these auxiliary choices. The
inequality holds for every allowed test and point, including t0=T.

## Definition checks

The only project predicates in the statement closure are
`IsViscositySubsolution`, `IsViscositySupersolution`, and their conjunction
`IsViscositySolution`, in
`lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean`.

- **Body: PASS.** The subsolution tests all C1 upper touching functions with
  `φ_t + H(t,x,D_x φ) ≤ 0`; the supersolution tests lower touching functions
  with the reverse inequality; the solution is exactly the conjunction.
- **Carrier/type: PASS.** Real-valued functions on time × Euclidean space,
  with dual-valued differentials. Riesz identification with a Euclidean
  gradient preserves the norm and the derivative pairing. The instantiated
  time domain is open, so the relative extrema agree with ambient local
  extrema at each point tested by the PDE.
- **Representative independence: PASS.** No quotient representatives occur.
  The predicates depend only on u on the open cylinder because extrema are
  relative to it. The terminal conclusion depends only on its half-open
  cylinder; arbitrary ambient extensions of u do not affect it.
- **Characterization: PASS for these uses.** The predicates intentionally
  keep regularity and initial data separate; this theorem supplies the
  needed continuity and proves a local PDE test that uses no initial data.
  Constant shifts of tests remove normalization, and quadratic strictification
  removes strictness. The note does not equate this interior predicate with
  a full Cauchy problem including its initial value.
- **Arbitrary choice: PASS.** No `Classical.choose`, selected derivative,
  integral, order supremum, or fallback value occurs in these definitions.
  The derivative is uniquely determined because each test is C1.

## Vacuity, junk values, readability, and weak-target checks

With T=1, H₀=0, u=0, and φ=0 every hypothesis holds and every contact point
in `(0,1]` is both a local maximum and minimum; both conclusions read
0<=0. Thus strictness is not accidentally required and the endpoint is
nonvacuous. At dimension d=0 the same proof is the scalar time-only result;
the time cylinder is still nonempty for T>0.

The excluded initial endpoint matters: with u=0, H₀=0, and φ(t,x)=t,
u-φ has a maximum relative to `[0,T]` at time zero, but φ_t=1 would violate
the subsolution inequality. This countercheck verifies the sharp endpoint
orientation rather than supplying a counterexample to the actual theorem.
Terminal continuity also matters: setting u=0 for t<T and u(T,x)=1 makes
an upward jump; a positive-slope test at T can touch from above relative
to the slab and fail the inequality. The actual `ContinuousOn` hypothesis
excludes this case.

`fderiv` is used only on a globally C1 test, so it cannot be Lean's zero
fallback for a nondifferentiable function. No integral or division appears
in the public statements. The denominator T-t used internally is strictly
positive at the interior test points and is not evaluated by the conclusion.
No compact-support, scalar-duality, vector-valued target, or L1 weak
compactness assertion occurs, so those listed traps do not apply. The target
is precisely the terminal test extension required by comparison, with both
signs and all tests, rather than a weaker interior-only lemma. Its
assumptions have direct ordinary PDE interpretations.

## Mechanical warnings and validation

The parent auditor verified the export input hash and ran the read-only
`mfg.check_coherence(root, False)` implementation without a rebuild. It
reported no warning or problem for this note. The seven-note
`coherence.disguised_theorems` result was empty, so there is no hidden
nullary Prop in this target's project closure. The sole global coherence
failure was the stale generated ledger; the generic backlog of upstream
notes is separate. Neither was changed during this audit. The current
cached challenge result marks all three terminal targets pass. No build,
audit record, or git-writing command was run.

Verdict: PASS

The three targets faithfully express the terminal-time test principle,
with disclosed and justified localization and regularity refinements.
No excess premise, vacuous class, junk derivative, or endpoint reversal
was found.
