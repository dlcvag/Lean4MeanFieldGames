# Fidelity comparison: Periodic-Cost-Hamiltonian

## Source premises (recorded before opening the note or Lean)

Source: Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`literature/books/Tran2021/Hamilton--Jacobi-AMS-Tran.pdf`, Chapter 6,
pp. 177–179, especially Section 6.1.2; Section 6.2.1, pp. 182–183 reuses
these definitions. The source copy was read in the main checkout's literature
library because this worktree has no literature directory.

The setting is the flat finite-dimensional torus T^n, with real momentum and
velocity vectors in R^n and the Euclidean scalar product. The chapter's original
Hamiltonian is continuous, uniformly coercive in momentum, and convex in momentum
at every spatial point (6.1). Section 6.1 fixes a positive discount parameter;
that parameter does not enter the cost-space or Hamiltonian definitions.
After the compact-control reduction, fix h > 0. The control set is the CLOSED
Euclidean ball of radius h centered at zero. For EVERY jointly continuous real
cost phi on T^n times that ball, and EVERY y in T^n and p in R^n, set
H_phi(y,p) = max_{|v| <= h} (p dot v - phi(y,v)). No convexity, positivity,
or differentiability of phi is assumed. All such phi form the real vector space
C(T^n times closed ball). Periodic lifts have period every integer vector in y.
The maximum exists: the ball is nonempty compact and the objective is continuous.
The cost is defined only on the ball, so extensions outside it cannot affect H.
Section 6.2 retains this definition while changing the discount parameter to zero.

## Comparison and verdict

Verdict: PASS

The note accurately distinguishes the source's domain from the total Lean
operations and the larger ambient space of extensions. It does not claim that
this ambient submodule is literally the source's space of continuous functions.
The source citation key `tranHamiltonJacobiEquationsTheory2021` matches
`bibliography/mfgv10_nn.bib:16365`. The cited chapter TeX fragment is not present
in the available source folder; its mathematical content is verified against
printed p. 179 of the PDF, rather than treating the unverified TeX line numbers
as evidence.

Inspected definitions: `lean/PDEBase/Spec/HamiltonJacobi/EvaluationCones.lean:41`,
`:49`, and `:61`; periodicity is expanded from
`lean/AnalysisBase/Spec/Domains/Torus.lean:27`. There is no challenge to compare.

## Binder and field accounting

Classifications concern the mathematical role of each argument; making an
operation total adds no hypothesis to the source-domain claim. In particular the
unrestricted function argument is not a claim that arbitrary functions are
admissible source costs.

| Binder or hypothesis | Classification | Explanation |
| --- | --- | --- |
| `n : ℕ` (implicit in the predicate and Hamiltonian; explicit in the submodule) | standing | Finite Euclidean dimension; the note also describes the harmless zero-dimensional case. |
| `h : ℝ` in all three definitions | source | Source radius, positive in its application; the note explicitly specifies all other inputs as well. |
| `φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ` | typing | Ambient extension of a source cost, with admissibility supplied by the predicate rather than built into the function type. |
| `ContinuousOn φ (univ ×ˢ closedBall 0 h)` | source | Joint continuity on the closed control strip, not just separate continuity. |
| `v : EuclideanSpace ℝ (Fin n)` and `v ∈ closedBall 0 h` in the predicate | source | Every velocity in the closed ball, including its boundary. |
| `IsPeriodic (fun y => φ (y,v))` | standing | Functions on the unit flat torus lift to integer-periodic functions. |
| `IsPeriodic` implicit dimension `d := n` | typing | Same spatial dimension. |
| `IsPeriodic` implicit target `E := ℝ` and argument `f := fun y => φ (y,v)` | typing | Specialization of the generic periodicity predicate. |
| `k : Fin n → ℤ` in `IsPeriodic` | standing | Every integer lattice translation. |
| `x : EuclideanSpace ℝ (Fin n)` and equality `f (x + k) = f x` | standing | Every spatial point, with equality under those translations. |
| `PeriodicContinuousBall.carrier` | source | Exactly the predicate above, representing admissible extensions. |
| `PeriodicContinuousBall.zero_mem'` | typing | Submodule law: zero is continuous and periodic. |
| `PeriodicContinuousBall.add_mem'`, its two functions and their membership hypotheses | typing | Sum closure follows from joint continuity and periodicity of both summands. |
| `PeriodicContinuousBall.smul_mem'`, scalar `c : ℝ`, function and membership hypothesis | typing | Real scalar closure; no sign restriction. |
| `y : EuclideanSpace ℝ (Fin n)` in `evalHamiltonian` | source | Arbitrary spatial point represented by a periodic lift. |
| `p : EuclideanSpace ℝ (Fin n)` in `evalHamiltonian` | source | Arbitrary real momentum, unrestricted in norm. |
| Image-bound variable `v` and `v ∈ closedBall 0 h` in `evalHamiltonian` | source | Exactly the source's compact control set. |

The submodule has no extra project-defined fields or hidden analytic assumptions.
The generic `SmoothPeriodic` structure in the imported torus file is not used by
these three definitions; in particular no smoothness of costs is imposed.

## Separate definition checks

**IsPeriodicContinuousOnBall.** Body: PASS, the conjunction gives exactly joint
continuity of the restriction and integer periodicity on each permitted velocity
slice. Carrier/type: PASS, real functions on two Euclidean factors with a
predicate recording admissibility. Representative independence: PASS on the
strip, since integer translations leave values unchanged. Characterization:
PASS as a predicate on extensions, not as an injective encoding of torus costs.
Arbitrary choice: PASS, no choice of spatial representative or extension is made
by this predicate.

**PeriodicContinuousBall.** Body: PASS, its carrier is precisely the preceding
predicate. Carrier/type: PASS as a real submodule of ambient functions, explicitly
larger than the source space. Representative independence: PASS for restriction
to torus costs, but ambient equality deliberately distinguishes extensions.
Characterization: PASS with exactly the distinction the note states. Restriction
is linear and onto: lift a continuous torus cost to the strip and assign zero
outside; continuity is required only on the strip. Conversely the quotient map
from Euclidean space to the torus is open, as is its product with the ball, so a
continuous periodic restriction descends continuously. Its kernel consists of
functions zero on the strip. Arbitrary choice: PASS, the submodule makes no
choice of extension. The displayed closure proofs impose no extra condition.

**evalHamiltonian.** Body: PASS, image under `v ↦ inner ℝ p v - φ (y,v)` and
real `sSup`, with the correct sign and closed ball. Carrier/type: PASS, a real
operation totalized exactly as disclosed in Statement item 3. Representative
independence: PASS for admissible costs; equal restrictions give equal image sets,
and integer changes of y give equal objective functions. Characterization: PASS
on the source domain: for h > 0 the ball contains zero and is compact in finite
dimension; the objective is continuous and therefore attains its maximum. That
maximum is its real supremum. Arbitrary choice: PASS on this domain, where the
least upper bound is unique. Outside it, the documented zero fallback is a
convention, not an extremum or an optimization witness. No maximizer is chosen
by this definition.

## Boundary cases, junk values, and scope

Zero is an admissible cost for every radius; the inline submodule proof supplies
a Lean witness. For n ≥ 1 and h ≥ 0, the cost φ(y,v) = y_1 fails periodicity at
v = 0, so admissibility is substantive. For h < 0 the strip is empty and the
predicate holds for every function, as the note says. For n = 0 every function
on the one-point ambient space is continuous and periodic. At h = 0 the genuine
maximum is -φ(y,0); coercivity is not claimed there. For positive h, zero cost
gives h|p| by Cauchy–Schwarz and the maximizing velocity h p/|p| when p ≠ 0;
when p = 0 any control works.

For arbitrary costs, nonempty bounded images have their genuine real supremum,
even without attainment. Empty or unbounded-above images have value zero under
the real conditional-completeness convention. The note correctly distinguishes
an objective unbounded above from a cost merely unbounded: its negative reciprocal
example gives the former, while the positive reciprocal example has supremum -1.
These are explicit warnings against using the total operation as a source
Hamiltonian without admissibility. No derivatives, integrals, or division occur
in the audited definitions. The derivative example in Behaviour is under C¹
regularity and cancels the two identical scalar products at p = Dψ(y).

No theorem or witness with uncontrolled constant dependencies is asserted by
these definitions. For the Behaviour bounds one can take
M = max_{T^n × closedBall} |φ|, depending on φ, h and dimension, not on y or p.
Compactness, periodicity and boundedness then yield the stated uniform estimates.
The source's convexity follows because a supremum of affine functions of p is
convex; continuity follows from uniform continuity on the compact quotient for
φ and the bound h|p-p'|. No assumptions from (6.1) need to be separately imposed
on φ: they follow for H_phi on the source domain.

Readability: the predicate, closed control ball and submodule have ordinary
mathematical meanings. This is preparatory notation, explicitly not a substitute
for the representation theorems. None of the compact-support, L-infinity duality,
vector-target, or L-one weak-compactness traps enters these scalar definitions.
No source misprint was found in the audited passage.

## Mechanical checks

`mfg.py coherence` emitted no disguised-theorem warnings, including none about
these definitions. It did report that
`book/PDEBase/HamiltonJacobi/Periodic-Cost-Hamiltonian.tex` does not match its note
and that `docs/ledger.csv` is out of date. Those generated-record discrepancies
are reported here and left unchanged; they do not alter the checked note-to-Lean
meaning. The command also reports 467 upstream declarations without notes across
the project; it emits no target-specific warning for this audit.

Only this comparison was written. No other panel comparison was read, no build
or audit-recording command was run, and no git write was performed.
