# Fidelity comparison: Cauchy existence by Perron's method

Auditor: codex (OpenAI); 2026-12-07. This comparison was written independently,
without reading another system's comparison or the seeded-test fixtures.

## Source premises reconstructed before opening the note, Lean, or challenge

Source checked: Tran, *Hamilton--Jacobi Equations: Theory and Applications*
(2021), bibliography key `tranHamiltonJacobiEquationsTheory2021`, chapter 1,
section on Perron's method for Cauchy problems. The local source is
`literature/books/Tran2021/chapter1-HJ.tex`.
The Perron theorem and adjoining remark occupy lines 1663–1783; the later
Lipschitz theorem and proof occupy lines 1790–1871. Bibliography entry checked
in `bibliography/mfgv10_nn.bib`.

For every finite Euclidean dimension n, an autonomous Hamiltonian
H : R^n × R^n → R satisfies all of the following:

- For each R > 0, H restricted to R^n × B(0,R) is bounded and uniformly continuous.
- Uniform coercivity: for every real A there is a radius R so that H(x,p) ≥ A
  for every x and every p with |p| ≥ R.
- The initial function u0 : R^n → R is C¹ and has finite global C¹ norm;
  in particular its values and its first derivatives are bounded.

These imply a constant C0 > 0 bounding |H(x,Du0(x))| at every x. The barriers
are u0(x) − C0 t and u0(x) + C0 t. The source defines u as the pointwise
supremum of continuous viscosity subsolutions lying between those barriers.
It asserts a viscosity solution to u_t + H(x,Du) = 0 for all positive times,
with u(x,0) = u0(x). The source explicitly allows possible discontinuity of
this initial Perron envelope. Its following remark adds the structural
condition (1.13): one C > 0 works for all x,y,p,q, with
|H(x,p)−H(y,p)| ≤ C(1+|p|)|x−y| and
|H(x,p)−H(x,q)| ≤ C|p−q|. Under that condition comparison identifies the
upper and lower envelopes and yields continuity and uniqueness. The next
section proves uniform Lipschitz bounds in space and time under these same
three groups of assumptions.

Standing conventions: real-valued functions, Euclidean norms, autonomous H,
C¹ touching tests in the open positive-time cylinder, initial trace at zero,
and BUC on every finite time slab (the book's definition at lines 307–325).
A finite horizon T > 0 is arbitrary; it is a restriction of the global-time
conclusion. The solution may depend on H, u0 and the dimension; the finite-slab
boundedness constant may also depend on T. The source does not require a
prescribed Perron envelope or solution as an input hypothesis. Its barrier
constant is uniform in x, and its regularity constants are uniform in time.

This source reconstruction was saved before reading the target note or Lean.

## Verdict

Verdict: PASS

The note faithfully states the actual existential theorem, including its
weaker Hamiltonian hypotheses, global-in-time witness, initial trace,
finite-slab BUC, and two separate uniform Lipschitz constants. There is no
hypothesis supplying the sought solution, no unproved comparison principle
hidden in a bundle, and no junk derivative or supremum in the conclusion.
The comparison is with an explicitly disclosed strengthening of the source,
not a claim that the source's printed hypotheses are identical. The independent
argument below checks this strengthening.

## Binder and hypothesis table

Write E = `EuclideanSpace ℝ (Fin d)` and E* = `E →L[ℝ] ℝ`. Rows mentioning a
nested quantifier enumerate the actual quantifiers, not additional assumptions.
`IsViscositySolution` is the only project-defined predicate in the target's
statement closure; its two defining conjuncts and all their binders are
expanded below. It is not a structure with undisclosed fields.

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ`, the finite Euclidean spatial dimension | standing |
| `H : E → E* → ℝ`, arbitrary autonomous real Hamiltonian | source |
| Representation of momentum by continuous linear functionals rather than vectors, with the same Euclidean dual norm | typing |
| `hH_cont : Continuous (Function.uncurry H)` | source |
| `hcoer`, uniform momentum coercivity | source |
| `hcoer` binder `M : ℝ`, arbitrary target level | source |
| `hcoer` witness `R : ℝ`, allowed to depend on M and H | source |
| `hcoer` binder `x : E`, universally quantified after R | source |
| `hcoer` binder `p : E*`, universally quantified after R | source |
| `hcoer` antecedent `R ≤ ‖p‖` | source |
| `hcoer` conclusion `M ≤ H x p` | source |
| `hH_bdd`, uniform boundedness on every momentum ball | source |
| `hH_bdd` binder `R : ℝ`, arbitrary radius | source |
| `hH_bdd` witness `C : ℝ`, independent of x and p | source |
| `hH_bdd` binder `x : E`, universally quantified after C | source |
| `hH_bdd` binder `p : E*`, universally quantified after C | source |
| `hH_bdd` antecedent `‖p‖ ≤ R` | source |
| `hH_bdd` bound `abs (H x p) ≤ C` | source |
| `u₀ : E → ℝ`, prescribed initial datum | source |
| `hu₀ : ContDiff ℝ 1 u₀` | source |
| `hu₀_bdd`, bounded values of the initial datum | source |
| `hu₀_bdd` witness `M : ℝ`, a global value bound | source |
| `hu₀_bdd` binder `x : E` | source |
| `hu₀_bdd` condition `abs (u₀ x) ≤ M` | source |
| `L₀ : ℝ`, a supplied global derivative bound | source |
| `hDu₀` binder `x : E`, arbitrary point | source |
| `hDu₀ : ∀ x, ‖fderiv ℝ u₀ x‖ ≤ L₀` | source |
| Conclusion witness `C₀ : ℝ`, one time/barrier constant | source |
| Conclusion witness `U : ℝ × E → ℝ`, one function for all positive horizons | source |
| Values of U at negative times, present only because its ambient type is total | typing |
| Conclusion `0 ≤ C₀` | source |
| Initial-trace binder `x : E` | source |
| Initial-trace equation `U (0,x) = u₀ x` | source |
| Barrier binder `t : ℝ` | source |
| Barrier antecedent `0 ≤ t` | source |
| Barrier binder `x : E` | source |
| Lower barrier `u₀ x − C₀*t ≤ U (t,x)` | source |
| Upper barrier `U (t,x) ≤ u₀ x + C₀*t` | source |
| Boundedness binder `T : ℝ` | standing |
| Boundedness antecedent `0 < T` | standing |
| `Bornology.IsBounded (U '' (Icc 0 T ×ˢ univ))`, bounded real values on the slab | source |
| Uniform-continuity binder `T : ℝ` | standing |
| Uniform-continuity antecedent `0 < T` | standing |
| `UniformContinuousOn U (Icc 0 T ×ˢ univ)` | source |
| PDE binder `T : ℝ` | standing |
| PDE antecedent `0 < T` | standing |
| `IsViscositySolution (Ioo 0 T) (fun _ x p => H x p) U` | source |
| Time argument ignored by `fun _ x p => H x p` | standing |
| Joint-Lipschitz witness `L : ℝ` | source |
| Joint-Lipschitz condition `0 ≤ L` | source |
| Joint-Lipschitz binder `t : ℝ` | source |
| Joint-Lipschitz antecedent `0 ≤ t` | source |
| Joint-Lipschitz binder `s : ℝ` | source |
| Joint-Lipschitz antecedent `0 ≤ s` | source |
| Joint-Lipschitz binder `x : E` | source |
| Joint-Lipschitz binder `y : E` | source |
| Joint-Lipschitz conclusion `abs (U (t,x) − U (s,y)) ≤ L*‖x−y‖ + C₀*abs (t−s)` | source |
| `IsViscositySolution` parameter `d`, inherited from the theorem | standing |
| `IsViscositySolution` parameter `I`, instantiated as the open interval `(0,T)` | standing |
| `IsViscositySolution` parameter `H`, instantiated as the autonomous H | source |
| `IsViscositySolution` parameter `u`, instantiated as U | source |
| `IsViscositySolution` conjunct `IsViscositySubsolution I H u` | source |
| `IsViscositySolution` conjunct `IsViscositySupersolution I H u` | source |
| `IsViscositySubsolution` parameter `d`, inherited finite dimension | standing |
| `IsViscositySubsolution` parameter `I`, instantiated as `(0,T)` | standing |
| `IsViscositySubsolution` parameter `H`, instantiated as the autonomous H | source |
| `IsViscositySubsolution` parameter `u`, instantiated as U | source |
| Subsolution binder `φ : ℝ × E → ℝ`, arbitrary test function | source |
| Subsolution condition `ContDiff ℝ 1 φ` | source |
| Subsolution binder `t₀ : ℝ` | source |
| Subsolution condition `t₀ ∈ I` | source |
| Subsolution binder `x₀ : E` | source |
| Subsolution condition `IsLocalMaxOn (u − φ) (I ×ˢ univ) (t₀,x₀)` | source |
| Subsolution test conclusion `Dφ(t₀,x₀)(1,0) + H t₀ x₀ (Dφ(t₀,x₀) ∘ inr) ≤ 0` | source |
| `IsViscositySupersolution` parameter `d`, inherited finite dimension | standing |
| `IsViscositySupersolution` parameter `I`, instantiated as `(0,T)` | standing |
| `IsViscositySupersolution` parameter `H`, instantiated as the autonomous H | source |
| `IsViscositySupersolution` parameter `u`, instantiated as U | source |
| Supersolution binder `φ : ℝ × E → ℝ`, arbitrary test function | source |
| Supersolution condition `ContDiff ℝ 1 φ` | source |
| Supersolution binder `t₀ : ℝ` | source |
| Supersolution condition `t₀ ∈ I` | source |
| Supersolution binder `x₀ : E` | source |
| Supersolution condition `IsLocalMinOn (u − φ) (I ×ˢ univ) (t₀,x₀)` | source |
| Supersolution test conclusion `0 ≤ Dφ(t₀,x₀)(1,0) + H t₀ x₀ (Dφ(t₀,x₀) ∘ inr)` | source |

Here `source` on `hH_cont` and `hH_bdd` means the two components of the source's
strip-BUC condition, not that their conjunction is equivalent to strip-BUC.
The source's unused uniform-continuity assumption has genuinely been removed;
this is the strengthening assessed below, not an extra premise. Quantifying
boundedness over real R adds no restriction at negative R (the ball is empty).
Closed-ball boundedness follows from source open-ball boundedness by choosing
a larger radius; continuity follows locally from strip uniform continuity.
The source's C > 0 may be represented by a nonnegative constant without loss,
since a nonnegative bound can always be enlarged to a positive one.

## Source against note

The note's Statement and Fidelity explicitly disclose removal of both strip
uniform continuity and the structural Lipschitz condition. They also say that
the Perron family is restricted to functions uniformly Lipschitz in space,
and do not claim to identify this supremum with the book's unrestricted
supremum. The target is existence, so proving it by a different family is
not a change to its promised witness. The title names existence and the
Fidelity names the existence part of Theorem 1.36; this is not offered as the
whole existence-and-uniqueness theorem.

The source's Theorem 1.38, additionally checked after the initial reconstruction
at lines 1880–1919, also removes the structural condition, retaining strip-BUC.
Its following sentence says BUC Lipschitz initial data suffice. The present
note expressly assumes bounded C¹ data and bounded derivative; its Fidelity
quotes `con:u-0-Perron`, the printed theorem's C¹ condition. It does not claim
to formalize the additional BUC-Lipschitz-data extension.

The explicit barriers recover the initial value, rather than assuming it or
proving only the PDE. BUC is asserted on every finite closed slab, not on the
whole infinite-time cylinder; this matches the source's convention and avoids
incorrect global boundedness (for instance H(p)=‖p‖+1 has solution U=−t for zero
data). The same U, C₀ and L work for all T, so there is no hidden dependence
on the horizon in the solution or in its Lipschitz constants.

The upper-barrier sign is correctly plus. The note names the existing source
misprint record, row 26 of `paper_registry/misprints/Tran2021.md`; source line
1836 has the incorrect minus sign. The gradient-of-test-function reading of
the source's viscosity definition is also covered by row 1 of that file.
No additional source misprint was found requiring an edit outside this audit.

## Independent check of the strengthened assertion

This sketch checks the actual weaker assumptions, rather than inferring
validity merely from an accepted Lean proof. Choose C ≥ 0 bounding H on the
momentum ball of radius L₀. Choose L ≥ max(L₀,0) large enough that
‖p‖ ≥ L implies H(x,p) ≥ C. Bounded C¹ data are L-Lipschitz by the segment
mean-value inequality. Thus the lower barrier is a genuine subsolution and
belongs to the family F of continuous subsolutions between the two barriers,
L-Lipschitz in x. F is nonempty and pointwise bounded above for t > 0.

For h ≥ 0 and v ∈ F, the function
max(v(t+h,x)−Ch, u₀(x)−Ct) belongs to F. The backward-shift construction uses
the lower barrier for t ≤ h and max(v(t−h,x)−Ch, u₀(x)−Ct) for t > h. Its two
pieces agree continuously at h by the barriers; near the seam its value is
squeezed between the lower barrier and u₀(x)+Ct−2Ch. A touching upper test at
the seam therefore gives the lower-barrier subsolution inequality. Both
constructions preserve spatial L-Lipschitz continuity and the upper barrier.
Taking suprema gives each side of |u(t+h,x)−u(t,x)| ≤ Ch. The pointwise
supremum is also L-Lipschitz in x, hence jointly continuous.

Stability of a continuous supremum gives the subsolution inequality; this
step uses continuity of H only near a touching point, not uniform continuity
in all x. For a lower test ψ violating the supersolution inequality, the time
Lipschitz bound implies ψ_t ≥ −C, and hence H(x,Dψ) < C. Coercivity forces
‖Dψ‖ < L at the contact point. Continuity leaves a small neighborhood on which
both the strict PDE inequality and the strict gradient bound persist. After
strictifying contact, max(u,ψ+ε) inside a small cylinder, joined to u outside,
is a subsolution, remains below the upper barrier, and remains L-Lipschitz
in each spatial slice. For the last claim split a segment at the boundary
of the ball; the two Lipschitz estimates add to L times the segment length.
This is a strictly larger member of F, contradicting its supremum property.
If u meets the upper barrier at contact, that classical supersolution gives
the test inequality directly. Thus u is a solution. The barriers extend u
continuously to the exact datum at zero. They give boundedness on finite
slabs, while the joint Lipschitz estimate gives uniform continuity there.

This verifies a genuine strengthening under the very same concrete Euclidean
setting, not an abstract-setting extrapolation under plan.md section 14.
There is no new restricting hypothesis to classify as `ruled` or `excess`.
The inspected implementation in `PerronCauchyExistenceFamily.lean` and
`PerronCauchyExistenceBump.lean` implements these steps and does not require an
extra comparison theorem or a supplied continuous envelope.

## Note against Lean and challenge

The signature in `lean/PDEBase/HamiltonJacobi/PerronCauchyExistence.lean`,
lines 58 onward, and the signature in
`Challenges/PDEBase/HamiltonJacobi/CauchyExistence.lean` are identical.
The challenge imports only Mathlib and `PDEBase.Spec.HamiltonJacobi.Viscosity`;
it does not import the production solution. All four numbered assertions in
the note are present in the theorem, including both the t=0 initial equation
and barriers for t=0, and spatial and temporal Lipschitz bounds for every pair
of nonnegative times. The interior PDE on every `(0,T)` covers every t > 0.
The order `(t,x)` and dual-momentum representation are innocuous coordinate
choices; Riesz duality is isometric in the Euclidean setting.

The solution witness may depend on d, H, u₀ and the supplied derivative bound
L₀, and on choices of valid scalar bounds. C₀ can be chosen from a bound for
H on the radius-L₀ momentum ball; L can depend on L₀ and the coercivity radius
at level C₀. Neither depends on t, s, x, y or T. The bound on |u₀| is needed
only to make the solution bounded on finite slabs. This agrees with the
source's dependence of estimates on the datum and Hamiltonian; neither
source nor target claims a dimension-only or data-independent constant.

One nonmaterial prose imprecision: Fidelity describes C₀ as the maximum of
zero and a supremum, but the implementation chooses any bound C from
`hH_bdd L₀` and takes `max C 0`. The Statement asks only for existence of
C₀ and never for a minimal or canonical value. The described supremum choice
is valid too, because the ball is nonempty and H is bounded there.

## Definition checks

- Body: PASS. `IsViscositySolution` is exactly the conjunction of the two
  test inequalities. The time derivative is Dφ(1,0); spatial derivative is
  Dφ composed with `inr`. The signs are the standard sub/supersolution signs.
- Carrier/type: PASS. Real functions on a finite Euclidean space-time cylinder,
  real continuous-linear spatial covectors and an autonomous real H match
  the equation. C¹ test functions are sufficient. Uniform continuity and
  the initial datum are separate explicit conclusions, not missing fields.
- Independence of representatives: PASS. These are actual pointwise functions,
  not almost-everywhere equivalence classes. Extrema are relative to the
  cylinder, so extensions outside it are irrelevant. The 3 December 2026
  relative-extrema ruling in `docs/SPEC_CHANGES.md` is consistent with this;
  here I is open, making relative and ambient local extrema equivalent.
- Characterization: PASS. Global C¹ tests and domain-local C¹ tests give the
  same local derivative constraints by a cutoff equal to one near contact.
  Subtracting the contact value supplies equality at contact. Adding or
  subtracting a positive quadratic with zero first derivative turns a
  non-strict extremum into a strict one, so the source's strict touching
  convention causes no weakening. Separate BUC guarantees continuity of U.
- Arbitrary choice/junk: PASS. The predicate contains no `Classical.choose`,
  `sSup`, division or integral. Every use of `fderiv` in its test inequalities
  is protected by `ContDiff ℝ 1 φ`. The initial derivative is similarly
  protected by `hu₀`. Total values of U at negative times have no effect on
  any conclusion.

## Vacuity, weak targets, known traps, and mechanical warnings

For every dimension, H(x,p)=‖p‖, u₀=0 and L₀=0 satisfy the inputs. One may take
U=0, C₀=L=0: at any C¹ test touching the constant solution the full derivative
vanishes, so both PDE inequalities hold. This is an explicit mathematical
witness, not a Lean build. The theorem is not vacuous at d=0 either: E is a
singleton, and U(t)=u₀−H(0,0)t solves the corresponding ODE. Coercivity there
can choose a positive R to make the large-momentum premise empty, but the
PDE, trace and time estimate still have content. L₀ cannot be negative,
because `hDu₀` at the zero point implies 0 ≤ L₀.

In the proof, the real Perron supremum is used only for positive times, where
the lower barrier makes its set nonempty and the upper barrier bounds it.
The solution is separately set to u₀ at nonpositive times, so meaningless
supremum values outside the Perron cylinder cannot establish the trace.
No integral and no division-by-zero default enters the target. No weak
compactness, L∞ duality, compact-support/density argument, or vector-valued
range theorem occurs. The target is a full existential PDE solution with
initial trace and quantitative regularity, not just a barrier lemma.

Read-only `PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence` was run
centrally in this auditing worktree. It reported no warning specific to this
note or declaration, and no nullary-Prop/unproved-theorem warning in its
statement closure. The overall command exited 1 because of a stale generated
ledger, three missing note links in the separate No-Structure note, and five
unrelated open-task warnings; those do not supply evidence of a flaw here.
The closure was also read directly: all three project viscosity predicates
have the explicit parameters and test quantifiers expanded above. No build,
recording command, or git write was performed for this comparison.

## Form validation

The exact requested read-only command was run from this worktree after the
comparison was complete:

```text
python3 'tools/mfg.py' audit-form reviews/Cauchy-Existence-Perron-Lipschitz.codex.comparison.md
```

It exited 0 and reported: `the form is right (PASS)`. Production and challenge
theorem signatures were also compared as exact text and matched. There is no
`hjGradient` in this statement closure: its spatial derivative is the
continuous-linear-map composition with `inr`, as expanded in the table.
